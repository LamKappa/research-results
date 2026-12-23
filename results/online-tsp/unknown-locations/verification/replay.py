"""Rebuild, print theorem interfaces and check project axioms on the pinned SDK.
Run with Python 3.10+ and the specified Lean installation on PATH. No pip packages.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import argparse, json, os, re, shutil, subprocess, tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "formal"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOTS = "import Scope\nimport Smoke\n"
ENUM = """import Lean
""" + ROOTS + """open Lean
run_cmd do
  let env ← getEnv
  for (decl, _) in env.constants.toList do
    unless decl.isInternal do
      if (`OnlineRTSP).isPrefixOf decl || (`UnknownLocations).isPrefixOf decl then
        IO.println decl
"""
def digest(data):
    return sha256(data).hexdigest()
def ensure(b, why):
    if not b:
        raise SystemExit(why)
def encode(o):
    return (json.dumps(o, sort_keys=True, ensure_ascii=False, indent=2)+"\n").encode()
def names():
    table = json.loads((HERE/"claims.json").read_text())
    return [name for nos in table.values() for name in nos]
def read_audit(text):
    table = {}
    for line in text.splitlines():
        m = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        ensure(m is not None and m[1] not in table, line)
        ax = sorted(m[2].split(", ") if m[2] else [])
        ensure(set(ax) <= ALLOWED, line)
        table[m[1]] = ax
    return table

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, help="a new directory, outside the input tree")
    args = p.parse_args()
    dst = args.work
    if dst is None:
        dst = Path(tempfile.mkdtemp(prefix="oltsp-build-"))
    else:
        dst = dst.resolve()
        ensure(not dst.is_relative_to(SRC), "Use a separate build directory")
        dst.mkdir(parents=True, exist_ok=False)
    print("Working directory", dst, flush=True)
    os.environ.pop("LEAN_PATH", None)
    os.environ["LEAN_NUM_THREADS"] = "1"
    def call(tag, *cmd):
        result = subprocess.run(cmd, cwd=dst, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (dst/(tag+".txt")).write_bytes(result.stdout)
        ensure(result.returncode==0, "Failed at "+tag+" in "+str(dst))
        return result.stdout.decode()
    inputs = json.loads((HERE/"inputs.json").read_text())
    for f,h in inputs.items():
        path=Path(f)
        ensure(not path.is_absolute() and ".." not in path.parts, f)
        ensure(not (SRC/f).is_symlink() and digest((SRC/f).read_bytes())==h, f)
        (dst/f).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(SRC/f,dst/f)
    ensure(not (dst/".lake").exists(), "Unexpected cache")
    ensure(json.loads((dst/"lake-manifest.json").read_text())["packages"]==[], "Unexpected package")
    version = call("version","lean","--version").strip()
    ensure("4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, version)
    call("lake-version","lake","--version")
    build = call("build","lake","--no-cache","--wfail","build")
    ensure("Build completed successfully" in build, "Build incomplete")
    print(build.strip().splitlines()[-1], flush=True)
    def run(tag, text):
        f=dst/(tag+".lean")
        f.write_text(text,encoding="utf-8")
        return call(tag,"lake","env","lean",f.name)
    targets = names()
    ensure(len(set(targets))==len(targets),"Repeated target")
    api = """Cost.Standalone Cost.Certified Cost.WireRun Calendar
Observed.Priority Observed.Feed Observed.Inner Observed.Outer Observed.IncludesBatches
Observed.RatesFor Checkpoint.Online Checkpoint.Valid Checkpoint.Session"""
    run("statements",ROOTS+"".join("#check @"+n+"\n" for n in targets)+
        "".join("#print UnknownLocations."+n+"\n" for n in api.split()))
    declarations = sorted(run("enumerate",ENUM).splitlines())
    ensure(len(declarations)==len(set(declarations)) and set(targets)<=set(declarations),"Names differ")
    raw = run("axioms",ROOTS+"".join("#print axioms "+n+"\n" for n in declarations))
    table=read_audit(raw)
    ensure(set(table)==set(declarations),"Missing axiom result")
    smoke=run("examples",(dst/"Smoke.lean").read_text())
    print(smoke.strip())
    for f,h in inputs.items():
        ensure(digest((dst/f).read_bytes())==h, "Input changed: "+f)
    report = {
      "project_inputs":len(inputs),"source_modules":sum(n.endswith(".lean") for n in inputs),
      "input_map_sha256":digest(encode(inputs)),"claims_sha256":digest((HERE/"claims.json").read_bytes()),
      "names":len(table),"inventory_sha256":digest(encode(table)),
      "axiom_sets":dict(Counter(" + ".join(a) or "none" for a in table.values())),
      "claims": {k:table[k] for k in targets},"examples":smoke.strip().splitlines()}
    data=encode(report)
    (dst/"result.json").write_bytes(data)
    print("Names",len(table),"selected",len(targets),"summary",digest(data))
    expected=HERE/"result.json"
    if expected.is_file():
        ensure(expected.read_bytes()==data,"Difference from reference result")
        print("Reference result reproduced")
    else:
        print("No reference result supplied")
if __name__=="__main__":
    main()
