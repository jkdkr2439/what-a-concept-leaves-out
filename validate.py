"""Offline consistency checks for the article and supporting examples."""
import csv,json,re
from pathlib import Path
import fitz
root=Path(__file__).resolve().parent
def read(path):return (root/path).read_text(encoding="utf-8")
def check(condition,why):
    if not condition:raise ValueError(why)
def csv_data(name):
    return list(csv.DictReader(read("output/checks/"+name+".csv").splitlines()))
m=read("manuscript.md")
p=list(csv.DictReader(read("passages.csv").splitlines()))
check(len(p)==23 and len({row["AA"] for row in p})==len(p),"passage index")
urls=set(re.findall(r"\]\((https://[^)]+)\)",m))
with fitz.open(root/"output/pdf/What-a-Concept-Leaves-Out.pdf") as d:
    check(len(d)==len(d.get_toc())==19,"page and bookmark count")
    check("The changing role of an observation" in d[14].get_text(), "section 15 scope")
    check("Proposition 4." in d[15].get_text() and "Figure 4." in d[15].get_text(),"first agreement page")
    check(d.metadata["author"]=="Kevin T.N","byline")
    dest={a.get("uri","") for page in d for a in page.get_links()}
    check(dest==urls,"PDF citations vs Markdown")
    for entry in p:
        check(entry["link"] in dest and "AA "+entry["AA"] in m,"primary text")
    for pg in d:
        text=pg.get_text()
        check(not re.search(r"\ufffd|&#\d|[A-Z]:[\\/]|file:/|\{\{\d+\.\d+",text),"rendered text")
        check(all(w[0]>=60 and w[2]<pg.rect.width-60 and w[1]>20 and w[3]<pg.rect.height-20 for w in pg.get_text("words")),"page margins")
    print("PDF verified,",len(dest),"unique external targets including",len(p),"AA passages")
for path in re.findall(r"\]\((?!http)([^)]+)\)",m+read("README.md")):
    check((root/path).is_file(),path)
recap=json.loads(read("output/checks/checks.json"))
for model,key,n,f,g in [("memory","R",8,7,3),("archive","C",64,63,31)]:
    data=csv_data(model)
    zero=[row for row in data if row["Y"]=="0"]
    check(len(data)==n and len(zero)==f and sum(int(r[key]) for r in zero)==g,model)
    check((f-g)*g==recap[model]["conflicting_pairs"],model+" conflicts")
pairs=csv_data("pairs")
check(len(pairs)==4 and all((int(x["separated_by_S"])+int(x["separated_by_difference"])==1 and x["separated_by_L"]=="1") for x in pairs),"figure 3")
check(len(csv_data("burdens"))==101,"burden sweep")
from hashlib import sha256
audit=json.loads(read("output/checks/lean.json"))
src=root/audit["source"]
check(audit["exit_code"]==audit["warnings"]==0 and audit["sha256"]==sha256(src.read_bytes()).hexdigest(),"proof run vs source")
names=csv_data("theorems")
check(audit["named_theorems"]==len(names)==65 and all(row["theorem"] in read("output/checks/lean.log") for row in names),"theorem index")
check(set(audit["dependencies"])=={"propext","Quot.sound","Classical.choice"},"dependencies")
stats=json.loads(read("output/checks/stress.json"))
check([stats[k] for k in ("mass_tables","loss_trials","dependent_zero_equal_error_tables")]==[4845,174420,2780],"stress counts")
check(stats["zero_criterion_violations"]==0 and stats["nonnegative_value_violations"]==0,"decision properties")
check([tuple(row.values()) for row in csv_data("loss_switch")]==[("1","1","2/7","2/7","0"),("5","2","10/7","9/7","1/7")],"loss switch")
from itertools import permutations
from collections import Counter
paths=csv_data("deletion_traces")
check(len(paths)==18,"deletion steps")
ends=Counter()
for order in permutations("SLX"):
    records=[r for r in paths if r["order"]=="".join(order)]
    check(len(records)==3,"deletion order")
    before="SLX"
    for step,(j,rec) in enumerate(zip(order,records),1):
        proposed=before.replace(j,"")
        keep_drop="L" in proposed or ("S" in proposed and "X" in proposed)
        after=proposed if keep_drop else before
        cost=len(after)+2*int("L" in after)
        check(list(rec.values())[1:]==[str(step),before,j,proposed or "empty",str(int(keep_drop)),after,str(cost)],"deletion replay")
        before=after
    ends[before]+=1
check(dict(ends)==stats["deletion_outcomes"]=={"SX":2,"L":4},"remaining sets")
check([int(x) for x in re.findall(r"\\tag\{([0-9]+)\}",m)]==list(range(1,16)),"equations")
print("Models, Lean source hash, counterexamples, page bounds and internal links verified.")
