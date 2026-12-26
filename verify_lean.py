"""Run Lean, reject unexpected dependencies, and index theorem locations."""
from pathlib import Path
from hashlib import sha256
import os, json, re, subprocess, shutil, csv
root=Path(__file__).resolve().parent
folder=root/"formal"
out=root/"output"/"checks"
out.mkdir(parents=True,exist_ok=True)
lean=os.getenv("LEAN_EXE") or shutil.which("lean")
if not lean:
    raise SystemExit("Provide Lean 4.27.0 via PATH or set LEAN_EXE to its executable.")
def run(args):
    r=subprocess.run([lean,*args],cwd=folder,capture_output=True,encoding='utf-8')
    if r.returncode or r.stderr.strip():
        raise SystemExit(r.stdout+r.stderr)
    return r.stdout.strip()
version=run(["--version"])
pin=(folder/'lean-toolchain').read_text().strip().split(':v')[-1]
if "version "+pin+"," not in version:raise SystemExit("Unexpected toolchain "+version)
code=(folder/"Kant.lean").read_bytes()
body=code.decode('utf8')
if re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|run_tac|extern)\b',re.sub(r'/\-.*?\-/|--[^\n]*','',body,flags=re.S)):
    raise ValueError("Disallowed declaration or proof escape")
if re.findall(r"^import .+$",body,re.M)!=["import Std"]:
    raise ValueError("Unexpected imports")
names={}
stack=[]
for i,line in enumerate(body.splitlines(),1):
    if line.startswith("namespace "):stack.append(line.split()[1])
    if stack and line=="end "+stack[-1]:stack.pop()
    if line.startswith("theorem "):
        names[".".join(stack+[line.split()[1]])]=i
args=["-DwarningAsError=true","Kant.lean"]
report=run(args)
allow={"propext","Classical.choice","Quot.sound"}
used=set()
entries=[]
for line in report.splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    if not m or m[1] not in names: raise ValueError(line)
    deps=m[2].split(", ") if m[2] else []
    used.update(deps)
    entries.append([m[1],names[m[1]]," ".join(deps)])
if not names or list(names)!=[x[0] for x in entries] or used-allow:
    raise ValueError("Missing theorems, extra dependencies or different audit order")
with (out/"theorems.csv").open("w",encoding="utf-8",newline="") as f:
    w=csv.writer(f)
    w.writerow(["theorem","line","axiom_dependencies"])
    w.writerows(entries)
(out/"lean.log").write_text(version+"\nlean "+" ".join(args)+"\n"+report+"\n",encoding="utf-8")
audit=dict(toolchain=version,command="lean "+" ".join(args),working_directory="formal",
           source="formal/Kant.lean",sha256=sha256(code).hexdigest(),named_theorems=len(names),
           dependencies=sorted(used),warnings=0,exit_code=0)
(out/"lean.json").write_text(json.dumps(audit,indent=2)+"\n",encoding="utf-8")
print(json.dumps(audit,indent=2))
