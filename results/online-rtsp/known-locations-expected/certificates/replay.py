"""Reproduce the price certificate in a temporary directory. Read README.md first."""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

if not __debug__:
    raise SystemExit("Keep assertions enabled")
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
from budget import blob, check_data, digest, encode, require

NATIVE = ('verify.cpp','prices.hpp','credits.cpp','grid_check.cpp','curve_check.cpp')


def run(argv, **kwargs):
    return subprocess.run(argv, cwd=BASE, check=True, stdout=subprocess.PIPE, **kwargs).stdout


def compile_tool(name, tmp, compiler, checked):
    target = tmp/name
    flags = ['-std=c++17', '-O3', '-UNDEBUG']
    if checked:
        flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    run([compiler, *flags, name+'.cpp', '-o', target])
    return target


def terms(path):
    rows = [tuple(map(int, line.split())) for line in path.read_bytes().splitlines()]
    result = set(rows)
    require(len(result) == len(rows) and all(len(k) == 2 for k in result), 'duplicate or invalid key')
    return result


def scalar_pass(exe, tmp, tables):
    directory = tmp/'keys'
    directory.mkdir()
    env = dict(os.environ, RTSP_AUDIT_KEYS=str(directory))
    actual = run([exe, *tables], env=env)
    require(actual == blob(BASE/'scalar-check.txt'), 'independent cash or zero-bin estimate')
    print('Scalar pass:', actual.decode('ascii').splitlines()[-1], flush=True)
    return directory


def local_pass(exe, keys, actions, summaries):
    # The shape of a curve depends on the four code fields, quota and mesh.
    # Keep different meshes distinct. Each table also has its own action indices.
    by_family = defaultdict(set)
    operations = set()
    for name, (op, mesh) in actions.items():
        used = terms(keys/(name+'.keys'))
        require(len(used) == summaries[name]['count'][4], 'wrong number of curves')
        for which, quota in used:
            require(0 <= which < len(op) and 1 <= quota <= 8192, 'out-of-range key')
            item = (*op[which], quota)
            operations.add(item)
            by_family[item[0]].add((*item, mesh))
    require(len(operations) == 685555, 'distinct actions with quota')
    require(sum(map(len, by_family.values())) == 958573, 'distinct curves with mesh')
    for family, cases in sorted(by_family.items()):
        text = ''.join(' '.join(map(str, x))+'\n' for x in sorted(cases))
        reply = run([exe], input=text.encode('ascii')).decode('ascii').strip()
        require(reply.startswith('curves '+str(len(cases))+' '), 'curve coverage')
        print('Family', family, reply, flush=True)


def snapshots():
    return {f:digest(blob(BASE/f)) for f in (*NATIVE, 'budget.py', 'replay.py')}


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('mode', choices=['quick','example','local','primary','audit','full'],
                   nargs='?', default='quick')
    a.add_argument('--jobs', type=int, default=1, choices=range(1, 9))
    a.add_argument('--sanitize', action='store_true', help='require undefined-behavior sanitizer')
    args = a.parse_args()
    start = time.monotonic()
    before = snapshots()
    report, actions = check_data()
    print(encode({k: v for k,v in report.items() if k not in ('errors','bands')}).strip())
    print('Final margin', report['errors']['gap'], flush=True)
    if args.mode == 'quick':
        print('PASS quick. Saved prices assumed. No grid recomputation.')
        return
    compiler = shutil.which(os.environ.get('CXX', 'c++'))
    require(compiler, 'Set CXX to the name of a C++17 compiler')
    print(run([compiler,'--version']).decode().splitlines()[0], flush=True)
    primary = args.mode in ('primary','example','full')
    audit = args.mode in ('audit','example','full')
    detail = args.mode in ('audit','local','full')
    with tempfile.TemporaryDirectory(prefix='rtsp-') as scratch:
        tmp = Path(scratch).resolve()
        os.environ['CLANG_MODULE_CACHE_PATH'] = str(tmp/'modules')
        def native(name):
            return compile_tool(name, tmp, compiler, args.sanitize)
        if primary:
            exact = native('verify')
        if audit:
            grid = native('grid_check')
        if detail:
            keys = scalar_pass(native('credits'), tmp, actions)
            local_pass(native('curve_check'), keys, actions, report['bands'])

        def one(name):
            tic = time.monotonic()
            profile = 'profiles/'+name+'.txt'
            expected = 'outputs/'+name+'.txt'
            if primary:
                with (tmp/(name+'.log')).open('wb') as log:
                    got = run([exact, profile], stderr=log)
                require(got == blob(BASE/expected), 'primary output mismatch for '+name)
            if audit:
                visited = tmp/(name+'.visits')
                receipt = json.loads(run([grid, profile, expected, visited]))
                require(receipt['status'] == 'pass', 'grid check failed for '+name)
                require([receipt[k] for k in ('representatives','cells','tickets','runs','curves')]
                        == report['bands'][name]['count'], 'grid count for '+name)
                if detail:
                    require(terms(visited) == terms(keys/(name+'.keys')), 'curve set for '+name)
            print(name, digest(blob(BASE/expected)), 'elapsed', round(time.monotonic()-tic, 2),
                  flush=True)
            return name

        if primary or audit:
            selected = ['T49'] if args.mode == 'example' else list(actions)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                require(list(pool.map(one, selected)) == selected, 'incomplete grid traversal')
    require(before == snapshots() and report == check_data()[0], 'source or data changed')
    print('PASS', args.mode, 'elapsed', round(time.monotonic()-start, 2), 'seconds')
    if args.mode == 'example':
        print('Only T49 was recomputed. Other prices were assumed.')


if __name__ == '__main__':
    main()
