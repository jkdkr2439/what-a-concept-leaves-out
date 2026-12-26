"""Exhaustive finite checks and adversarial examples. Uses integer masses only.
No observations, sampling, or empirical estimates are used.
"""
from itertools import product, combinations, permutations
from fractions import Fraction as F
from pathlib import Path
import json,csv
ROOT=Path(__file__).resolve().parent
DEST=ROOT/'output'/'checks'
DEST.mkdir(parents=True,exist_ok=True)
def check(ok):
    if not ok: raise AssertionError("finite comparison failed")
def risk(m,fp=1,fn=1,aware=True):
    # Order of the masses is (S,L) = 00,01,10,11.
    a,b,c,d=m
    return F(min(a*fp,b*fn)+min(c*fp,d*fn) if aware else min((a+c)*fp,(b+d)*fn),sum(m))
def gain(m,fp=1,fn=1):
    return risk(m,fp,fn,False)-risk(m,fp,fn,True)
def tables(n):
    for a in range(1,n-2):
        for b in range(1,n-a-1):
            for c in range(1,n-a-b):
                yield a,b,c,n-a-b-c
count=0
collisions=[]
strict=[]
loss_trials=0
for n in range(4,21):
    for m in tables(n):
        count+=1
        a,b,c,d=m
        for fp,fn in product(range(1,7),repeat=2):
            loss_trials+=1
            val=gain(m,fp,fn)
            check(val>=0)
            check((val==0)==((a*fp-b*fn)*(c*fp-d*fn)>=0))
        if a*d!=b*c and gain(m)==0:
            collisions.append(m)
            if b>a and d>c and gain(m,5,2)>0:
                strict.append(m)
check(count==4845 and strict[0]==(1,2,1,3))
m=strict[0]
costs=[[fp,fn,str(risk(m,fp,fn,False)),str(risk(m,fp,fn,True)),str(gain(m,fp,fn))] for fp,fn in [(1,1),(5,2)]]
check(costs==[[1,1,"2/7","2/7","0"],[5,2,"10/7","9/7","1/7"]])
with (DEST/"loss_switch.csv").open("w",encoding="utf-8",newline="") as f:
    w=csv.writer(f)
    w.writerow(["false_positive_cost","false_negative_cost","risk_blind","risk_informed","gross_value"])
    w.writerows(costs)
worlds=[(s,l,s^l) for s,l in product(range(2),repeat=2)]
def adequate(cols):
    return all(a[1]==b[1] or any(a[i]!=b[i] for i in cols) for a,b in combinations(worlds,2))
names="SLX"
subsets=[k for i in range(4) for k in combinations(range(3),i)]
answers={"".join(names[j] for j in k) or "empty":adequate(k) for k in subsets}
check(all(adequate(k) for k in subsets if len(k)==2) and not adequate(()))

# Section 15.2. Try each test once and recompute against the current record.
def label(cols):
    return "".join(names[j] for j in cols) or "empty"

def trace_order(order):
    current=(0,1,2)
    for step,j in enumerate(order,1):
        proposed=tuple(k for k in current if k!=j)
        accept=adequate(proposed)
        after=proposed if accept else current
        check(adequate(after))
        yield (label(order),step,label(current),names[j],label(proposed),
               int(accept),label(after),sum((1,3,1)[k] for k in after))
        current=after

walks=[list(trace_order(order)) for order in permutations(range(3))]
ends=[walk[-1][-2] for walk in walks]
check(ends.count("SX")==2 and ends.count("L")==4)
with (DEST/"deletion_traces.csv").open("w",encoding="utf-8",newline="") as f:
    w=csv.writer(f)
    w.writerow(["order","step","before","try_drop","proposed","accepted","after","cost_after"])
    for walk in walks:
        w.writerows(walk)
# Count strict sign reversals with the total cost and benefit fixed.
def burden_reversal():
    return [(i,j) for i in range(101) for j in range(i+1,101) if 40-i>0>40-j]
check(len(burden_reversal())==2400)
result=dict(scope="Exact finite enumerations. No empirical frequencies.",positive_mass_total_range=[4,20],mass_tables=count,ordered_loss_pairs_per_table=36,loss_trials=loss_trials,
    nonnegative_value_violations=0,zero_criterion_violations=0,
    dependent_zero_equal_error_tables=len(collisions),lowest_total_dependent_example=collisions[0],
    smallest_example_with_strict_prediction_of_one_both_rows_and_positive_gain_at_costs_5_2=m,
    indicator_subsets=answers,deletion_outcomes={k:ends.count(k) for k in ("L","SX")},
    opposite_strict_sign_pairs_at_integer_percentages=len(burden_reversal()))
(DEST/'stress.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,indent=2))
