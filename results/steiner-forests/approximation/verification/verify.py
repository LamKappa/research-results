"""Verify the v3 manuscript map, proof inputs and optional local replays.

This tool checks integrity and pointers. Mathematical alignment is a separate review.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
F = ROOT / "formal"
STANDARD = {"Classical.choice", "propext", "Quot.sound"}
INPUTS = "2c0cf77083284c90cfad549821ded6a947d51c4a5f60c7f645084ee45a4eac11"
EDITION = "f59839af981a6bfdfbded2585128d91835f075ae23369a7aefc569bb8868b8f0"
LINES = "9b9d290f9e917661d2046da7fda487b438d901c4c21317493c61cb5ba2a804a7"
ADDED = "formal/RP/SF167/PaperLinks.lean"
SECOND = "RP.SF167.PaperLinks"
PORTABLE = "b58adf86411053f3db4b9bde07aa99c4053a60d8857ae469f72b972661292a20"
PREVIOUS = "9055a70e5a4fa7f5b2a8413997f81a3a562a44bb391424fc4bb754b5164fec6d"
MODEL = "ef45c25a12403eac001f043c82ef5c6f96cedaeab97dbf6aba362f915096f38c"
CONFIG = {"lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"}
PYTHON = [sys.executable, "-BI"]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(blob):
    return sha256(blob).hexdigest()


def path(name):
    result = ROOT / name
    need(
        not Path(name).is_absolute()
        and result.is_relative_to(ROOT)
        and result.resolve() == result
        and result.is_file(),
        "Bad file " + name,
    )
    return result


def read(name):
    return path(name).read_bytes()


def data(name):
    return json.loads(read("verification/" + name + ".json"))


def canonical(z):
    return (
        json.dumps(z, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n"
    ).encode()


def files():
    payload = json.loads(read("SHA256.json"))
    for name, h in payload.items():
        need(digest(read(name)) == h, "Digest mismatch in " + name)
    need(payload["model.md"] == MODEL, "Comparison specification changed")
    expected = data("inputs")
    inputs = read("verification/inputs.json")
    need(inputs == canonical(expected) and digest(inputs) == INPUTS, "Formal input digest")
    edition = data("edition")
    need(
        read("verification/edition.json") == canonical(edition)
        and digest(canonical(edition)) == EDITION
        and edition.keys() - expected.keys() == {ADDED}
        and expected.items() <= edition.items(),
        "Two-entry edition digest",
    )
    actual = set()
    for parent, dirs, fnames in os.walk(F):
        if Path(parent) == F:
            dirs[:] = [c for c in dirs if c not in (".lake", "ThirdParty")]
        for d in dirs:
            need(not (Path(parent) / d).is_symlink(), "Unexpected directory link")
        for f in fnames:
            if f.endswith(".lean") or f in CONFIG:
                actual.add((Path(parent) / f).relative_to(ROOT).as_posix())
    need(actual == edition.keys() and len(expected) == 1375, "Lean input set")
    for k, val in edition.items():
        need(k.startswith("formal/") and val == payload[k], "Formal file list mismatch in " + k)
    portable = "".join(f"{expected[k]}  {k[7:]}\n" for k in sorted(expected))
    need(digest(portable.encode()) == PORTABLE, "Relative input checksum")
    rows = "".join(f"{edition[k]}  {k[7:]}\n" for k in sorted(edition))
    need(digest(rows.encode()) == LINES, "Complete set of relative paths")
    old = data("changes")
    kinds = old["unchanged"] + old["changed"] + old["specific_to_v3"]
    need(len(kinds) == len(edition) and set(kinds) == edition.keys(), "Change inventory")
    need(
        old["previous_inputs"] == PREVIOUS
        and old["candidate_inputs"] == INPUTS
        and old["current_inputs"] == EDITION,
        "Version pair",
    )
    print("Matched", len(payload), "payload digests and", len(edition), "formal inputs")
    modules = {
        name[7:-5].replace("/", "."): name for name in expected if name.endswith(".lean")
    }
    done = set()
    pending = ["Candidate"]
    while pending:
        key = pending.pop()
        if key in done:
            continue
        need(key in modules, "Unsupplied module " + key)
        done.add(key)
        pending.extend(
            re.findall(
                r"^import ((?:Research|RP)(?:\.\w+)*)$", read(modules[key]).decode(), re.M
            )
        )
    need(done == modules.keys() and len(done) == 1372, "Project import closure")
    check_extension(edition, modules)
    manifest = json.loads(read("formal/lake-manifest.json"))
    pins = {d["name"]: d["rev"] for d in manifest["packages"]}
    need(
        len(pins) == 9 and pins["mathlib"] == "56a005855ea17e0b0958f73ec801ae140b0a1679",
        "Package versions",
    )
    return payload, pins


def check_extension(edition, modules):
    link = data("bridges")
    text = read(ADDED).decode()
    need(
        link["candidate"] == INPUTS
        and link["edition"] == EDITION
        and link["source"] == ADDED
        and link["source_sha256"] == edition[ADDED]
        and link["module"] == SECOND,
        "Supplementary entry",
    )
    entries = link["declarations"]
    queries = re.findall(r"^#print axioms (.+)$", text, re.M)
    need(
        len(queries) == 4
        and set(queries) == entries.keys() == link["axioms"].keys()
        and set(queries).isdisjoint(data("declarations")),
        "Supplementary names",
    )
    by_label = {item["label"]: item for item in data("claims")["claims"]}
    for name, entry in entries.items():
        need(1 <= entry["line"] <= len(text.splitlines()), name)
        line = text.splitlines()[entry["line"] - 1]
        need(line.startswith("theorem " + name.rsplit(".", 1)[-1] + " "), name)
        need(link["axioms"][name] == sorted(STANDARD), "Supplementary axiom set")
        target = by_label[entry["link"]]
        need(
            target["category"] == "Lemma"
            and target["number"] == str(entry["lemma"])
            and target["line"] == entry["tex_line"]
            and int(target["page"]) == entry["page"],
            "Supplementary position " + name,
        )
    need(
        Counter(e["lemma"] for e in entries.values()) == {2: 2, 21: 2},
        "Supplementary paper references",
    )
    # This entry depends only on modules in the main build. It is a second root.
    done, pending = set(), [SECOND]
    while pending:
        key = pending.pop()
        if key in done:
            continue
        done.add(key)
        source = ADDED if key == SECOND else modules[key]
        pending.extend(
            re.findall(r"^import ((?:Research|RP)(?:\.\w+)*)$", read(source).decode(), re.M)
        )
    need(len(done) == 628 and done - modules.keys() == {SECOND}, "Second import closure")
    print("Checked four additional declarations and their 627 shared project modules")


def declarations():
    decl = data("declarations")
    answers = data("axioms")
    commands = re.findall(r"^#print axioms (.+)$", read("formal/Candidate.lean").decode(), re.M)
    need(
        commands == sorted(decl) == sorted(answers) and len(commands) == 9420, "Axiom query set"
    )
    need(
        Counter(r["kind"] for r in decl.values()) == dict(T=9402, D=15, I=2, O=1),
        "Declaration counts",
    )
    need(all(set(a) <= STANDARD for a in answers.values()), "Additional recorded axiom")
    sources = {}
    for name, d in decl.items():
        key = d["source"]
        if key not in sources:
            sources[key] = read(key).decode().splitlines()
        text = sources[key]
        line = d["line"]
        need(1 <= line <= d["end"] <= len(text) + 1, "Declaration range " + name)
        short_name = name.split(".")[-1]
        s = text[line - 1]
        # Eight automatically generated field projections point to extends clauses.
        inherited = short_name.startswith("to") and "extends" in s and short_name[2:] in s
        need(short_name in s or inherited, "Declaration pointer " + name)
    print("Matched", len(commands), "axiom queries, their replies and declaration ranges")
    return decl, answers


def paper(payload, decl, answers):
    d = data("claims")
    for key, file in [
        ("paper", "paper.tex"),
        ("pdf", "paper.pdf"),
        ("project", "verification/inputs.json"),
        ("declarations", "verification/declarations.json"),
        ("axioms", "verification/axioms.json"),
    ]:
        need(d[key] == payload[file], "Paper index refers to a different " + file)
    lines = read("paper.tex").decode().splitlines()
    tags = {}
    for n, s in enumerate(lines, 1):
        for kind, title, key in re.findall(
            r"\\begin\{(main[A-C]|lemma|theorem|proposition|corollary)\}(?:\[([^\]]+)\])?\\label\{([^}]+)\}",
            s,
        ):
            need(key not in tags, "Duplicated label " + key)
            tags[key] = (n, kind, title)
    commands = re.findall(
        r"\\begin\{(?:main[A-C]|lemma|theorem|proposition|corollary)\}", "\n".join(lines)
    )
    need(
        len(tags) == len(commands) == 26 and list(tags) == [i["label"] for i in d["claims"]],
        "Numbered statements",
    )
    guide = read("verification/theorems.md").decode()
    used = set()
    for j, c in enumerate(d["claims"]):
        key = c["label"]
        n, kind, title = tags[key]
        need(
            n == c["line"] and str(c["number"]) == ("ABC"[j] if j < 3 else str(j - 2)),
            "Position " + key,
        )
        need(
            c["category"] == ("Theorem" if kind.startswith("main") else kind.title()),
            "Statement category",
        )
        need(kind.startswith("main") or title == c["title"], "Title " + key)
        subsection = guide.split("## " + key.replace(":", "-") + "\n", 1)[1].split("\n## ", 1)[
            0
        ]
        need(
            c["statement"] in subsection and c["resources"] in subsection, "Description " + key
        )
        need(
            f"../paper.tex#L{n}" in subsection
            and f"../paper.pdf#page={c['page']}" in subsection,
            "Paper anchors " + key,
        )
        need(c["roots"] and len(set(c["roots"])) == len(c["roots"]), "Empty or duplicate roots")
        for root in c["roots"]:
            v = d["roots"][root]
            q = decl[root]
            need(
                answers[root] == v["axioms"] and v["file"] == q["source"], "Input link " + root
            )
            need(all(v[x] == q[x] for x in ("line", "end", "kind")), "Location " + root)
            need(
                "["
                + chr(96)
                + root
                + chr(96)
                + "](../"
                + q["source"]
                + "#L"
                + str(q["line"])
                + ")"
                in subsection,
                "Missing anchor " + root,
            )
            used.add(root)
    need(used == d["roots"].keys(), "Unlinked proof pointers")
    print("Matched 26 manuscript statements to", len(used), "direct declaration pointers")
    print("These checks do not decide mathematical equivalence.")


def receipts(pins, payload, decl, answers):
    report = data("replay")
    need(
        report["project"] == report["lean_project_sha256"] == EDITION
        and report["portable"] == report["lean_root_lines_sha256"] == LINES
        and report["candidate_project"] == INPUTS
        and report["candidate_portable"] == PORTABLE
        and report["files"] == 1376
        and report["modules"] == 1373,
        "Run input set",
    )
    need(report["manifest"] == pins, "Recorded pins")
    need(
        report["main_query_output"] == digest(canonical(answers))
        and report["main_query_count"] == len(decl)
        and report["query_count"] == 9424,
        "Recorded axiom output",
    )
    check = report["main_independent_build"]
    need(
        check["source_files"] == 1375
        and check["clean_project_objects_before"] == 0
        and check["modules"] == 1372
        and check["status"] == 0
        and check["queries"] == len(answers),
        "Missing cold run",
    )
    supplement = report["supplement"]
    need(
        supplement["edition"] == EDITION
        and supplement["portable"] == LINES
        and supplement["source"] == payload[ADDED]
        and supplement["status"] == 0
        and supplement["module_count"] == 1373
        and supplement["reviewer_objects_before_extension"] == 1372
        and supplement["independent_queries"] == data("bridges")["axioms"]
        and supplement["author_cold_modules"] == 628
        and supplement["supplemental_claims"] == payload["verification/bridges.json"]
        and report["receipt_reader"] == payload["verification/verify.py"],
        "Missing or inconsistent second entry results",
    )
    need(
        report["partial_nanoda"]["run"]["status"] == 0
        and set(report["kernel_checks"]) == {"fresh", "kernel", "paranoid", "con_ron"}
        and all(m["status"] == 0 for m in report["kernel_checks"].values())
        and set(supplement["checks"]) == {"leanchecker", "paranoid", "ron", "nano"}
        and all(m["status"] == 0 for m in supplement["checks"].values())
        and supplement["export"]["sha256"] == supplement["export_sha256"]
        and supplement["export"]["roots"] == sorted(supplement["independent_queries"]),
        "Inconsistent recorded replay status",
    )
    common = data("export")
    need(
        common["indexed_declarations"] == len(decl)
        and set(common["axioms"]) == STANDARD
        and report["export_sha256"] == common["sha256"],
        "Export identity",
    )
    dependency = data("dependencies")
    need(
        dependency["full_export"] == common["sha256"]
        and dependency["records_reached"] == dependency["records"] == 45249
        and report["dependencies"]["reader_hash"] == payload["verification/dependencies.py"]
        and report["dependencies"]["actual_report_hash"]
        == payload["verification/dependencies.json"]
        and report["dependencies"]["difference"] == dependency["differences"],
        "Constructor-inclusive references",
    )
    conservative = dict(answers)
    for n, entry in dependency["differences"].items():
        need(entry["query"] == answers[n] and set(entry["traced"]) <= STANDARD, n)
        conservative[n] = entry["traced"]
    need(digest(canonical(conservative)) == dependency["closure_sha256"], "Axiom set digest")
    need(
        report["incomplete_attempts"]["full"]["status"] != 0
        and report["partial_nanoda"]["root_count"]
        == dependency["partial_replay"]["subset_queries"]
        and report["partial_nanoda"]["names_sha256"]
        == dependency["partial_replay"]["subset_names_sha256"],
        "Partial Nanoda scope",
    )
    small = data("main")
    mapped = data("claims")["roots"]
    outside = set(small["map_outside"])
    need(
        len(small["main_roots"]) == 6 and set(small["main_roots"]) <= decl.keys(),
        "Six main entries",
    )
    need(
        small["rate_proof_blocks"] == 2227 and small["indexed_declarations"] == 7944,
        "Main dependencies",
    )
    need(
        set(small["axioms"]) == STANDARD
        and outside <= mapped.keys()
        and len(mapped) - len(outside) == small["map_covered"],
        "Selected-map partition",
    )
    prices = data("rates")
    need(
        prices["config_sha256"] == payload["verification/rates/config.json"]
        and prices["stream_sha256"] == payload["verification/rates/tree.tsv"],
        "Prices changed",
    )
    need(
        len(prices["generated_lean"]) == 378
        and all(
            payload["formal/RP/SF167/" + f] == h for f, h in prices["generated_lean"].items()
        ),
        "Generated data inventory",
    )
    need(sum(prices["leaves"]) == 4811 and prices["tight"] == 1111, "Rate evidence")
    need(len(prices["negative"]) == 11, "Missing negative controls")
    print("Matched the two build records, export scope and numerical inputs")


def arithmetic(negative):
    cmd = PYTHON + [str(HERE / "check_rates.py")]
    if negative:
        cmd.append("--negative")
    result = subprocess.check_output(cmd)
    expected_report = data("rates")
    if not negative:
        del expected_report["negative"]
    need(canonical(expected_report) == result, "Numerical results differ")
    print("Recomputed the price inequalities and reconstructed all 378 formal data files")
    if negative:
        print("Rejected all eleven damaged copies at the specified tests")


def export_to(directory, env, decl, subset=False):
    dst = directory.resolve()
    need(not dst.is_relative_to(ROOT / "formal"), "Use a separate output directory")
    dst.mkdir(parents=True, exist_ok=False)
    tag = "main" if subset else "export"
    recorded = data(tag)
    names = recorded["main_roots"] if subset else sorted(decl)
    output = dst / ("main-export.log" if subset else "signature-export.log")
    with output.open("xb") as fp:
        subprocess.run(
            ["lake", "--no-cache", "env", "leanexport", "Candidate", "--", *names],
            cwd=F,
            stdout=fp,
            env=env,
            check=True,
        )
    cmd = PYTHON + [str(HERE / "inspect_export.py"), str(output)]
    measured = subprocess.check_output(cmd + (["--main"] if subset else []))
    need(
        json.loads(measured) == recorded,
        "Export differs from the recorded bytes or declaration set",
    )
    if not subset:
        shutil.copyfile(HERE / "checked.json", dst / "checked.json")
        extra = dst / "links-export.log"
        roots = sorted(data("bridges")["declarations"])
        with extra.open("xb") as fp:
            subprocess.run(
                ["lake", "--no-cache", "env", "leanexport", SECOND, "--", *roots],
                cwd=F,
                stdout=fp,
                env=env,
                check=True,
            )
        need(
            digest(extra.read_bytes()) == data("replay")["supplement"]["export_sha256"],
            "Supplementary export differs",
        )
    print("Matched the recorded Lean export and top-level declarations")


def build(args, decl, answers):
    env = os.environ.copy()
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"]:
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_ABORT_ON_PANIC"] = "1"
    if not args.existing:
        subprocess.run(
            PYTHON + [str(HERE / "bounded_build.py"), str(F), "--width", str(args.width)],
            env=env,
            check=True,
        )
        subprocess.run(
            ["lake", "--no-cache", "--wfail", "build", "+" + SECOND],
            env=env,
            cwd=F,
            check=True,
        )
    all_answers = answers | data("bridges")["axioms"]
    commands = "import Candidate\nimport " + SECOND + "\n"
    commands += "".join("#print axioms " + n + "\n" for n in sorted(all_answers))
    observed = subprocess.check_output(
        ["lake", "--no-cache", "env", "lean", "--stdin"],
        cwd=F,
        input=commands.encode(),
        env=env,
    ).decode()
    actual = {}
    for line in observed.splitlines():
        q = re.fullmatch(
            r"'(.+?)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line
        )
        need(q is not None, "Unexpected Lean output " + line)
        need(q[1] not in actual, "Repeated axiom answer " + q[1])
        actual[q[1]] = sorted(q[2].split(", ")) if q[2] else []
    need(actual == all_answers, "Axiom answers differ from the recorded set")
    print("Matched", len(actual), "live transitive axiom answers")
    if args.export_to:
        export_to(args.export_to, env, decl)
    if args.main_export_to:
        export_to(args.main_export_to, env, decl, subset=True)
    if args.fresh:
        subprocess.run(
            ["lake", "--no-cache", "env", "leanchecker", "--fresh", "--verbose", "Candidate"],
            cwd=F,
            env=env,
            check=True,
        )
        print("Replayed Candidate and its imports with leanchecker")
        subprocess.run(
            ["lake", "--no-cache", "env", "leanchecker", "--verbose", SECOND],
            cwd=F,
            env=env,
            check=True,
        )
        print("Replayed the four extra proofs against their imports")
    files()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--prices",
        action="store_true",
        help="recheck all compact data and regenerate Lean inputs",
    )
    parser.add_argument(
        "--negative", action="store_true", help="also run damaged controls, implies --prices"
    )
    parser.add_argument(
        "--build", action="store_true", help="run the bounded build and live axiom queries"
    )
    parser.add_argument(
        "--width",
        type=int,
        default=2,
        choices=[1, 2, 3, 4],
        help="maximum simultaneous build chains",
    )
    parser.add_argument(
        "--existing",
        action="store_true",
        help="query prebuilt project objects, skip the build step",
    )
    parser.add_argument(
        "--fresh",
        action="store_true",
        help="replay imports with leanchecker after the axiom queries",
    )
    parser.add_argument(
        "--export-to",
        type=Path,
        help="export terms to a new directory and compare them after the axiom queries",
    )
    parser.add_argument(
        "--main-export-to",
        type=Path,
        help="inspect the export from just six main entries in a new directory",
    )
    args = parser.parse_args()
    if args.existing and args.build:
        parser.error("choose either --existing or --build")
    payload, pins = files()
    decl, answers = declarations()
    paper(payload, decl, answers)
    receipts(pins, payload, decl, answers)
    if args.prices or args.negative:
        arithmetic(args.negative)
    if args.build or args.existing or args.fresh or args.export_to or args.main_export_to:
        build(args, decl, answers)
    print("Requested checks passed")


if __name__ == "__main__":
    main()
