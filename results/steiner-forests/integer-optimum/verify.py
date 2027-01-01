# SPDX-License-Identifier: Apache-2.0
"""Verification of the joint forest and LP, version 2 (Python 3.10+).

Adapted from the integer-optimum v1 verifier. Version 2 checks the combined inventory. Checks the added LP proof,
the two independent downstream files and the 141-sigma allowance.

With no option this checks the computational inputs only. Compilation requires an
already installed Lean 4.35.0 and the pinned dependency sources. Run only in
a dedicated local copy, outside any shared build coordinator. No fetch step.
"""
from __future__ import annotations
import argparse, shutil, hashlib, importlib.util, json, os, re, subprocess, sys, tempfile
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parent
V = ROOT / "verification"
P = ROOT / "numbers"
F = ROOT / "formal"
A = F / "Audit"
BASE = "e00786f051748d6c33c44795c364469bbf4a874fa08b1e01b6abf27e216fd95a"
EDITION = "1e1683e9c4dadef67d0be91e3f24c400dc1b9046417970d61ac7620401866b7a"
MAIN = "14f2494acacd03001700aeebb3f3ca17ed32d581bc3590c79997d7c4442c6be3"
NORMAL = "f34b2f13c60cb7c1f3d80e5b1d3bcd36a8ac43a032bd2598a5ed4550b793e2e9"
VERSION = "4.35.0"
REV = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
ENTRY = ("R65.steiner_forest", "R65.optimum", "R65.complete", "R65.execution")
H = lambda b: hashlib.sha256(b).hexdigest()
sha = lambda p: H(p.read_bytes())
read = lambda p: json.loads(p.read_bytes())
def check(value, description):
    if not value:
        raise ValueError(description)
def load(name):
    module = V / (name + ".py")
    spec = importlib.util.spec_from_file_location(name, module)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
def files():
    for p,h in read(V/"assets.json").items():
        check((ROOT/p).resolve()==ROOT/p and sha(ROOT/p)==h,("asset",p))
    check(sha(V/"inputs.json")==EDITION,"edition inventory")
    check(sha(V/"base-inputs.json")==BASE,"prior release inventory")
    doc=read(V/"base-inputs.json")
    for k,h in doc.items():
        p=ROOT/k
        check(p.is_file() and p.resolve()==p and sha(p)==h,("formal input",k))
    actual=set()
    for d,dirs,fs in os.walk(F):
        dirs[:]=[k for k in dirs if k!='.lake']
        check(not any((Path(d)/k).is_symlink()for k in dirs),"linked source directory")
        for n in fs:
            if n.endswith('.lean') or n in ('lakefile.toml','lean-toolchain','lake-manifest.json'):
                actual.add((Path(d)/n).relative_to(ROOT).as_posix())
    extension = load("audit_lp").extra_files()
    check(not set(doc)&set(extension) and actual == set(doc)|set(extension)
          and len(doc)==2479, "unexpected or missing formal files")
    check(read(V/"inputs.json") == doc | extension, "wrong combined source map")
    check(len(actual)==2523, "release population")
    lp = read(V/"lp/replay.json")
    check(lp["formal_release"]["sha256"]==EDITION,"release digest")
    ordered = H("".join(f"{b}  {a[7:]}\n" for a,b in sorted((doc | extension).items())).encode())
    check(ordered == lp["formal_release"]["root_lines_sha256"],"root-relative digest")
    checks = lp["packaged_checks"]["results"]
    check(len(checks)==8 and all(x["exit"]==0 for x in checks.values()),"downstream record")
    for lab,entry in checks.items():
        d=F if lab=="Journal.lean" else A
        check(sha(d/lab)==entry["sha256"],"downstream input "+lab)
    print(f"Version 2 {EDITION} | {len(actual)} Lean and configuration inputs")
    check(sha(V/"main.json")==MAIN, "wrong F1 inventory")
    m = read(V/"main.json")
    check(m=={k:v for k,v in doc.items() if not k.startswith("formal/Audit/")}, "formal inventory")
    digest = H("".join(f"{x}  {p[7:]}\n" for p,x in sorted(m.items())).encode())
    check(len(m)==2473 and digest==NORMAL, "input set")
    check(len(read(F/"lake-manifest.json")["packages"])==9, "dependency count")
    schema = read(V/"signposts.json")
    check(schema["core"]==MAIN and set(schema["entrypoints"])==set(ENTRY), "alignment version")
    names = set(schema["locations"])
    check(len(names)==130, "index")
    checked = read(V/"axioms.json")
    claims = read(V/"claims.json")
    check(len(checked)==34093 and set(checked)==set(claims), "transitive axiom roster")
    check(all(set(ax)<=STANDARD for ax in checked.values()), "unexpected axiom")
    check(sum(r["reachable"] for r in claims.values())==17297, "reachability")
    closure=read(V/'closure-table.json')
    cr=read(V/'closure-audit.json')
    check(cr["target"]==MAIN and set(closure)==set(checked),"closure")
    check({k for k,v in checked.items() if closure[k]!=v}==set(cr["differences"]) and len(cr["differences"])==16, "cached vs closure")
    check(all(set(checked[k])<=set(closure[k])<=STANDARD for k in closure),"uncached axioms")
    check(all(set(closure[k])==STANDARD for k in ENTRY),"entry axioms")
    check(set(ENTRY)<=names, "missing entry")
    for name in names:
        loc = schema["locations"][name]
        check(loc["sha256"]==m["formal/"+loc["file"]], ("location",name))
        check(loc["reachable"] and all(loc[k]==v for k,v in claims[name].items()), ("binding",name))
        lines = (F/loc["file"]).read_text(encoding="utf-8").splitlines()
        check(0 < loc["begin"] <= loc["end"] <= len(lines) and
              name.split(".")[-1] in lines[loc["begin"]-1], ("lines",name))
    rows = (P/"lean.txt").read_text(encoding="utf-8").splitlines()
    check(len(rows)==530, "numeric binding roster")
    for line in rows:
        sig, path = line.split("  ")
        check(m["formal/RP/SF165/"+path]==sig, ("numeric file",path))
    print(f"F1 {MAIN} | {len(m)} inputs | {len(names)} signposts | {len(checked)} archived axiom lists")
    return m
def plan(m, width):
    driver = load("bounded_build")
    graph = driver.modules(F, "Candidate")
    lean = {"formal/"+n.replace(".","/")+".lean" for n in graph}
    check(lean=={k for k in m if k.endswith(".lean")}, "incomplete imports")
    seen = set()
    batches = list(driver.batches(graph, width))
    for goals, batch in batches:
        check(len(goals)<=width and not seen&batch and set(goals)<=batch, "invalid batch")
        check(all(graph[item]<=seen|batch for item in batch), "out-of-order batch")
        seen.update(batch)
    check(seen==set(graph), "incomplete batches")
    print("Candidate closure",len(graph),"modules",len(batches),"stages, width",width)
    new,extra = load("audit_lp").plan(driver,graph)
    return driver,graph,new,extra
def numbers():
    with tempfile.TemporaryDirectory(prefix="sf-c21-p3-") as d:
        dst = Path(d)
        for name in ("replay","bind"):
            extra = (["--lean",str(F/"RP/SF165"),"--manifest",str(dst/"lean.txt")]
                     if name=="bind" else [])
            args = [sys.executable,"-BI",str(P/(name+".py")),"--source",str(P),
                    "--out",str(dst/(name+".json")),*extra]
            subprocess.run(args,check=True,cwd=dst)
            got = read(dst/(name+".json"))
            base = read(P/(name+".json"))
            meta=got.pop("hashes")
            for f,h in meta.items():
                local=dst/f if f=='lean.txt' else (P/f if f.endswith('.py') else P/'checks'/f)
                check(sha(local)==h,("changed during replay",f))
            check(got==base, ("numeric disagreement", name))
        check((dst/"lean.txt").read_bytes()==(P/"lean.txt").read_bytes(), "binding mismatch")
        shutil.copytree(P/"checks",dst/"checks")
        subprocess.run([sys.executable,"-BI",str(ROOT/"checker"/"budget.py"),
                        "--replay",str(dst/"replay.json")],check=True,cwd=dst)
    print("PASS independent rational calculations, negative controls and 530-file Lean data binding")
def setup():
    for key in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LAKE_HOME","GIT_DIR","GIT_WORK_TREE"):
        os.environ.pop(key,None)
    os.environ.update(GIT_ALLOW_PROTOCOL="file",GIT_NO_LAZY_FETCH="1",GIT_CONFIG_NOSYSTEM="1",
        GIT_TERMINAL_PROMPT="0",GIT_OPTIONAL_LOCKS="0",MATHLIB_NO_CACHE_ON_UPDATE="1",
        LEAN_NUM_THREADS="1")
    check(not (F/".lake/package-overrides.json").exists(),"Please use the pinned packages without an override.")
    for n in read(F/"lake-manifest.json")["packages"]:
        dep=F/".lake/packages"/n["name"]
        check(dep.is_dir(),f"Supply pinned local packages before running Lean. Missing {dep}")
        def git(*args):
            return subprocess.check_output(["git","-C",str(dep),*args],text=True).strip()
        check(git("rev-parse","HEAD")==n["rev"],("wrong revision",dep))
        check(git("status","--porcelain","--untracked-files=no")=="",("modified dependency",dep))
        check(not git("ls-files","--others","--exclude-standard","--","*.lean"), ("extra dependency source",dep))
    v=subprocess.check_output(["lean","--version"],cwd=F,text=True).strip()
    check(VERSION in v and REV[:12] in v, ("wrong Lean",v))
    print(v)
def lean(inp,extra=None):
    args=["lake","--no-cache","env","lean","-M4700","-DwarningAsError=true","--stdin"]
    env=os.environ.copy()
    if extra:env.update(extra)
    p=subprocess.run(args,input=inp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     text=True,cwd=F,env=env)
    if p.returncode:
        print(p.stdout[-3000:], file=sys.stderr)
        raise RuntimeError(("Lean failed",p.returncode))
    return p.stdout
Q=re.compile(r"'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
def answer(text):
    actual={}
    for s in text.splitlines():
        if not s.strip():continue
        m=Q.fullmatch(s)
        check(m is not None,("unrecognized axiom answer",s[:200]))
        n,d=m.groups()
        check(n not in actual,("repeated answer",n))
        actual[n]=sorted(x.strip() for x in d.split(",")) if d else []
        check(set(actual[n])<=STANDARD,("extra axiom",n))
    return actual
def audit(all_names):
    check(len(lean((A/"C21Contract.lean").read_text()).strip())>0, "independent target gave no answer")
    trace=answer(lean((A/"Traces.lean").read_text()))
    check(set(trace)=={"C21TraceAudit."+n for n in
                       ("all_traces","answers","tapeIn_separates","tapeOut_separates")}, "trace receipt")
    decimal=answer(lean((A/"Decimal.lean").read_text()))
    check(set(decimal)=={"C21NumericAudit."+n for n in
          ("printed","at_recorded_precision","charged_margin","common_budget")}, "decimal receipt")
    expected=read(V/"axioms.json")
    names=sorted(expected) if all_names else sorted(read(V/"signposts.json")["locations"])
    check(all(re.fullmatch(r"[^\s;#\x00]+",k) for k in names), "invalid query name")
    for start in range(0,len(names),2400):
        group=names[start:start+2400]
        result=lean("import Candidate\n"+"".join("#print axioms "+n+"\n" for n in group))
        check(answer(result)=={n:expected[n] for n in group},("axiom drift",start))
        print("Fresh Lean queries",start+len(group),"/",len(names),flush=True)
    if all_names:load("full_graph").run(A,lean)
    load("audit_lp").run(lean,answer,all_names)
    print("PASS independent type assertions, trace and decimal proofs, queried axioms")
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--numbers",action="store_true",help="rerun exact independent price and clock calculations")
    p.add_argument("--plan",action="store_true",help="check the bounded build plan without Lean")
    p.add_argument("--width",type=int,choices=[1,2,3],default=2)
    p.add_argument("--build",action="store_true",help="bounded Lake build with installed dependency sources")
    p.add_argument("--audit",action="store_true",help="check both theorem families, contracts, new modules and run semantics")
    p.add_argument("--all",action="store_true",help="audit all located public names, including definitions")
    opts=p.parse_args()
    m=files()
    if opts.numbers:numbers()
    if opts.plan or opts.build:driver,graph,new,extra=plan(m,opts.width)
    if opts.build or opts.all or opts.audit:
        setup()
        if opts.build:
            driver.build(F,graph,opts.width,"Candidate")
            driver.build(F,new,opts.width,load("audit_lp").ENTRY,dirty=extra)
        if opts.all or opts.audit:audit(opts.all)
        files()
    elif not opts.numbers:
        print("No Lean proof was run by this command.")
if __name__=="__main__":
    sys.dont_write_bytecode=True
    check(__debug__, "do not use optimization flags")
    main()
