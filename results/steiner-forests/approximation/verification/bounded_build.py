"""Bound the number of unfinished dependency chains presented to Lake at once.

Run with a fresh copy of the formal source tree and pinned dependencies.
No project object is supplied. Every target is still checked by Lake.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys


def modules(base: Path, root: str) -> dict[str, set[str]]:
    pending = [root]
    graph = {}
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        path = base / (name.replace(".", "/") + ".lean")
        if not path.is_file() or path.is_symlink():
            raise FileNotFoundError(path)
        children = set(re.findall(r"^import ((?:RP|Research)(?:\.\w+)*)$", path.read_text(encoding="utf-8"), re.M))
        graph[name] = children
        pending.extend(children)
    return graph


def batches(graph: dict[str, set[str]], bound: int):
    dependents = {k: set() for k in graph}
    waiting = {k: set(v) for k, v in graph.items()}
    for key, deps in graph.items():
        for dep in deps:
            dependents[dep].add(key)
    rank = {k: 0 for k in graph}
    # Long downstream chains first. Never schedule a dependent with a missing input.
    for _ in range(len(graph) + 1):
        old = rank.copy()
        for dep, rest in dependents.items():
            rank[dep] = max((1 + old[v] for v in rest), default=0)
        if rank == old:
            break
    else:
        raise ValueError("cyclic imports")
    while waiting:
        frontier = [k for k, deps in waiting.items() if not deps]
        frontier.sort(key=lambda k: (-rank[k], k))
        if not frontier:
            raise ValueError("cyclic imports")
        covered = set()
        goals = []
        for k in frontier[:bound]:
            path = {k}
            while True:
                options = [child for child in dependents[k] if child in waiting and waiting[child] <= path]
                if not options:
                    break
                k = min(options, key=lambda name: (-rank[name], name))
                path.add(k)
            goals.append(k)
            covered.update(path)
        yield goals, covered
        for k in covered:
            del waiting[k]
        for k in covered:
            for child in dependents[k]:
                if child in waiting:
                    waiting[child].discard(k)


def build(base: Path, graph: dict[str, set[str]], bound: int, root: str, dirty=None):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "1"
    done = 0
    command = ["lake", "--no-cache", "--wfail", "build"]
    for goals, covered in batches(graph, bound):
        done += len(covered)
        if dirty is not None and not covered & dirty:
            continue
        print(f"Through {done}/{len(graph)}", *goals, flush=True)
        subprocess.run(command + ["+" + target for target in goals], cwd=base, env=env, check=True)
    if done != len(graph):
        raise ValueError("incomplete schedule")
    subprocess.run(command + ["+" + root], cwd=base, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal", type=Path)
    parser.add_argument("--width", type=int, default=2, choices=[1, 2, 3, 4])
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    root = "Candidate"
    base = args.formal.resolve()
    graph = modules(base, root)
    if args.plan:
        print(len(graph), "modules,", len(list(batches(graph, args.width))), "stages")
        return
    build(base, graph, args.width, root)


if __name__ == "__main__":
    main()
