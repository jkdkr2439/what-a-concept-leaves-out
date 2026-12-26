"""Finite illustrations in What a Concept Leaves Out. No data about people."""
import csv
import itertools as it
import json
from fractions import Fraction as F
from math import prod
from pathlib import Path

HOME = Path(__file__).resolve().parent / "output" / "checks"
HOME.mkdir(parents=True,exist_ok=True)
def rows(n):
    return list(it.product((0,1),repeat=n))
def save(name,cols,items):
    with (HOME/(name+".csv")).open("w",encoding="utf-8",newline="") as f:
        out=csv.writer(f)
        out.writerow(cols)
        out.writerows(items)
def require(condition):
    if not condition:
        raise ValueError("A stated model implication failed.")
def conflict_pairs(cases,goal):
    return [(x,y) for x,y in it.combinations(cases,2) if x[goal]!=y[goal]]
def minimal(cases,goal,columns):
    pairs=conflict_pairs(cases,goal)
    sufficient=[]
    for size in range(len(columns)+1):
        for idx in it.combinations(columns,size):
            if any(set(i)<=set(idx) for i in sufficient): continue
            if all(any(x[i]!=y[i] for i in idx) for x,y in pairs):
                sufficient.append(idx)
    return sufficient

# Bayes decisions under 0/1 loss. The signal is optional before acquisition.
def risk(prior,goal,signal):
    groups={}
    for w,p in prior.items():
        obs=tuple(w[i] for i in signal)
        b=groups.setdefault(obs,[F(0),F(0)])
        b[w[goal]]+=p
    return sum(min(g) for g in groups.values())
states=rows(2)
save("classroom",["incentive_S","lesson_line_L"],states)
prior={x:F(1,4) for x in states}
for i in [0,1]:
    require(minimal(states,i,[0,1])==[(i,)])
table=[]
for name,case in [("uniform",prior),("linked",{w:(F(1,2) if w[0]==w[1] else F(0)) for w in states})]:
    for target in (0,1):
        for sig in ((0,),(1,),(0,1)):
            r0=risk(case,target,())
            r=risk(case,target,sig)
            table.append([name,"SL"[target],"".join("SL"[i] for i in sig),r0,r,r0-r,r0-r-F(1,10)])
            require(r==0 if target in sig or name=="linked" else r==F(1,2))
save("decisions",["prior","target","signal","base_risk","risk_after","gross_value","net_if_bought_at_0.1"],table)
# The extra signal tells whether the two bits differ, not either bit alone.
joint={w+(w[0]^w[1],):p for w,p in prior.items()}
require([risk(joint,1,cols) for cols in [(0,),(2,),(0,2),(1,)]]==[F(1,2),F(1,2),0,0])
require(set(minimal(list(joint),1,[0,1,2]))=={(0,2),(1,)})
pairs=conflict_pairs(list(joint),1)
def code(a): return ''.join(str(k) for k in a[:2])
output=[]
for i,j in it.product([0,1],repeat=2):
    u,w=(i,0,i),(j,1,1-j)
    require((u,w) in pairs or (w,u) in pairs)
    output.append([code(u),code(w)]+[int(u[k]!=w[k]) for k in (0,2,1)])
require(len(pairs)==len(output))
save("pairs",["history_1","history_2","separated_by_S","separated_by_difference","separated_by_L"],output)
toy=[(F(1,2),F(1,2)),(F(1,4),F(1))]
require({ability*inclusion for ability,inclusion in toy}=={F(1,4)})
save("selection",["capacity_rate","recorded_given_capacity","visible_rate"],[[a,b,a*b] for a,b in toy])
summary={}
for name,keys,goal in [("memory","ARQ",1),("archive","COWJPK",0)]:
    worlds=rows(len(keys))
    zeros=[w for w in worlds if prod(w)==0]
    conflicts=conflict_pairs(zeros,goal)
    save(name,list(keys)+["Y"],[list(w)+[prod(w)] for w in worlds])
    summary[name]={"all":len(worlds),"Y0":len(zeros),"Y0_with_target_1":sum(x[goal] for x in zeros),
          "conflicting_pairs":len(conflicts),
          "inclusion_minimal_extra_sets":["".join(keys[i] for i in t) for t in minimal(zeros,goal,range(len(keys)))],
          "without_target":["".join(keys[i] for i in t) for t in minimal(zeros,goal,[i for i in range(len(keys)) if i!=goal])]}
    require(summary[name]["inclusion_minimal_extra_sets"]==[keys[goal]])
    require(not summary[name]["without_target"])
require(summary["memory"]["conflicting_pairs"]==12)
require(summary["archive"]["conflicting_pairs"]==992)
spec=[]
for m,g in rows(2):
    speak=int(2*m+2*g>1)
    spec.append((m,g,1,speak))
save("spectators",["moral_M","gain_G","cost","speaks"],spec)
require({m for m,g,c,y in spec if y}=={0,1})
require({m for m,g,c,y in spec if y and not g}=={1})
require({x[0] for x in spec if x[-1] and not x[0]}=={0})
save("eligibility",["independent_I","sex_condition_X","passes_I_alone","passes_both"],
     [(i,x,i,i*x) for i,x in rows(2)])
war=[]
for pct in range(101):
    charge=F(pct,100)*100
    net=40-charge
    war.append((pct,charge,net,int(net>0)))
require([war[p][2] for p in (20,40,80)]==[20,0,-40])
save("burdens",["share_percent","borne","net","supports_if_strictly_positive"],war)
summary["notice"]="Logical states and assigned payoffs only. Counts are not frequencies in any population."
(HOME/"checks.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
print(json.dumps(summary,indent=2))
