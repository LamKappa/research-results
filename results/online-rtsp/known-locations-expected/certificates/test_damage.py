"""Destructive tests in memory only. The release directory stays unchanged."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import budget as b

if not __debug__:
    raise SystemExit('Keep checks enabled')


def test():
    names = []

    def rejects(title, fn, *args):
        try:
            fn(*args)
        except (ValueError, IndexError, UnicodeError, StopIteration):
            names.append(title)
            return
        raise RuntimeError('Undetected change: '+title)

    data = b.blob(b.ROOT/'index.tsv')
    index = b.parse_index(data)
    rejects('index missing C2', b.parse_index, b'\n'.join(data.splitlines()[:-1]))
    rejects('gap at first boundary', b.parse_index, data.replace(b'T01\t4000\t',b'T01\t4001\t'))
    rejects('duplicate table', b.parse_index, data.replace(b'T01\t', b'A0\t'))
    rejects('last row does not cover 3', b.parse_index, data.replace(b'\t1000000\t1000\t',b'\t999999\t1000\t'))
    inp = b.blob(b.ROOT/'profiles/A0.txt')
    result = b.blob(b.ROOT/'outputs/A0.txt')
    cfg, bands, *_ = b.read_profile(index['A0'], inp)
    scalar = b.integer_fields(b.blob(b.ROOT/'scalar-check.txt').decode().splitlines()[1].split(' ',1)[1])
    b.aggregate(cfg, bands, result, scalar)

    def mutate(data, row, col, change):
        lines = data.splitlines()
        fields = lines[row].split()
        fields[col] = str(change(int(fields[col]))).encode()
        lines[row] = b' '.join(fields)
        return b'\n'.join(lines)+b'\n'

    def bad_input(title, row, col, replacement):
        item = mutate(inp, row, col, lambda _: replacement)
        rejects(title, b.read_profile, index['A0'], item)

    ops, intervals, knots = map(int, inp.splitlines()[2].split())
    bad_input('unrecognized version', 0, 0, 16400)
    bad_input('zero clock resolution', 1, 7, 0)
    bad_input('nonintegral slot', 3, 1, 111)
    bad_input('unknown action', 3, 0, 9)
    bad_input('forbidden restart parameter', 3, 3, 1)
    bad_input('cut touches end', 3+ops, 0, 80)
    bad_input('zero band weight', 3+ops, 3, 0)
    bad_input('wrong first knot', 3+ops+intervals, 0, 1)
    first = next(i for i in range(4+ops+intervals, 4+ops+intervals+50)
                 if len(inp.splitlines()[i].split()) > 1)
    bad_input('ticket mass over one', first, 2, 10000001)
    bad_input('out-of-range operation', first, 1, ops)
    rejects('truncated knots', b.read_profile, index['A0'], b'\n'.join(inp.splitlines()[:-1]))
    rejects('extra table field', b.read_profile, index['A0'], inp+b'1\n')

    def bad_output(title, row, col):
        item = mutate(result, row, col, lambda x:x+1)
        rejects(title, b.aggregate, cfg, bands, item, scalar)

    bad_output('income minimum', 1, 1)
    bad_output('joint peak', 1, 4)
    bad_output('missing representative', 2, 1)
    bad_output('altered band income', 3, 2)
    bad_output('altered surcharge', 5, 3)
    bad_output('first bin', 4, 1)
    bad_output('interior bin', 6, 131)
    rejects('trailing output', b.aggregate, cfg, bands, result+b'END\n', scalar)

    # A mass transfer can fool checks of totals and peaks alone. The fixed
    # input hash and the two grid computations bind the entire vector.
    shifted = mutate(mutate(result,4,2,lambda x:x+1),4,3,lambda x:x-1)
    u,v=(list(map(int, a.splitlines()[4].split()[1:])) for a in (result,shifted))
    b.require(u!=v and u[0]==v[0] and sum(u)==sum(v), 'mass transfer test setup')
    rejects('two bins with sum and first price unchanged',
            b.require, b.digest(shifted) == index['A0'][4], 'changed columns')
    rejects('short scalar vector', b.aggregate, cfg, bands, result, scalar[:-1])
    print('Rejected',len(names),'of',len(names),'changes')
    for name in names:
        print('  '+name)


if __name__ == '__main__':
    test()
