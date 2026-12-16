#!/usr/bin/env python3
"""Deterministic, untrusted generator. Usage: python3 generate.py b002906.txt
Lean independently recomputes every numerator (no native_decide or external axiom).
The OEIS data remain the named empirical input, not a theorem about the 2044
actual Taylor coefficients. No other files are downloaded."""
from pathlib import Path
import hashlib, sys
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='0817490117b9241730e1bb2ff33583c41a3d6402980d5dad3428759c2ff3fc0b'
pairs=[tuple(map(int,x.split())) for x in raw.splitlines()]
assert [i for i,a in pairs]==list(range(2044))
x=[v for _,v in pairs]
assert min(x)>0 and x[0]==1
def scale(m):
    b=1;s=0
    for i in range((m+1)//2):
        s+=b*(m-2*i)*x[m-2*i]
        b=-b*(m-i)//(i+1)
    assert s%m==0 and s>0
    return s//m
t=[0]+[scale(m) for m in range(1,len(x))]
path=Path(__file__).resolve().parent/'AppB'
path.mkdir(exist_ok=True)
def prev(var,i):return f'{var}{i}' if i>0 else '[]'
with (path/'Data.lean').open('w') as f:
    print('import AppB.Core\nnamespace AppendixB',file=f)
    print('def a0 : Nat := 1',file=f)
    for m in range(1,2044):
        print(f'def a{m} : List Nat := {x[m]} :: {prev("a",m-2)}',file=f)
        print(f'def t{m} : Nat := {t[m]}',file=f)
        print(f'def b{m} : List Nat := t{m} :: {prev("b",m-1)}',file=f)
    print('end AppendixB',file=f)
stop=0
name='Data'
while stop<2043:
    nxt=min(stop+100,2043)
    new=f'Block{nxt:04d}'
    with (path/(new+'.lean')).open('w') as f:
        print(f'import AppB.{name}\nnamespace AppendixB\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000',file=f)
        for m in range(stop+1,nxt+1):
            last='base' if m==1 else f'cert{m-1}'
            print(f'theorem step{m} : checkSum {m} t{m} a{m} 0 1 0 0 = true := by decide +kernel',file=f)
            print(f'theorem cert{m} : transform {m} a{m} {prev("a",m-1)} b{m} := more {m-1} t{m} {x[m]} {prev("a",m-2)} {prev("a",m-1)} {prev("b",m-1)} step{m} {last}',file=f)
        print('end AppendixB',file=f)
    stop=nxt;name=new
print('Input SHA verified; generated all 2,043 nonconstant checks.')

from pathlib import Path
from math import comb

def pv(k,m):return str(k)+str(m) if m else ('[]' if k!='power' else '(1,0)')
lo=0;old='Step';u=1;v=0
while lo<2043:
    hi=min(2043,lo+135)
    name=f'Samples{hi:04d}'
    with (path/(name+'.lean')).open('w') as out:
        print('import AppB.'+old+'\nimport AppB.Data\nnamespace AppendixB\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000',file=out)
        for j in range(lo+1,hi+1):
            u,v=-u+15*v,-u-v
            k=t[j]*j*comb(j-1,11)*8**(2043-j)
            print(f'def power{j} : Pair := ({u},{v})',file=out)
            print(f'def raw{j} : Pair := ({u*k},{v*k})',file=out)
            print(f'def yy{j} : List Pair := raw{j} :: {pv("yy",j-1)}',file=out)
            prev=f'sampleOK{j-1}' if j>1 else 'sampleBase'
            print(f'theorem sampleOK{j} : samples {j} b{j} = (power{j},yy{j}) :=\n  sampleStep {j-1} t{j} {pv("b",j-1)} {pv("power",j-1)} {pv("yy",j-1)} {prev} power{j} raw{j} (by decide +kernel) (by decide +kernel)',file=out)
        print('end AppendixB',file=out)
    old=name;lo=hi

from pathlib import Path

for w in (23,25,27):
    wt=[1]
    for j in range(42):
        new=[0]*(len(wt)+w-1)
        for a,v in enumerate(wt):
            for l in range(a,a+w):new[l]+=v
        wt=new
    assert sum(wt)==w**42 and len(wt)==42*(w-1)+1
    with (path/f'Weights{w}.lean').open('w') as f:
        print('import AppB.Window\nnamespace AppendixB\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0',file=f)
        print(f'def kernel{w} : List Nat := [{",".join(map(str,wt))}]',file=f)
        print(f'theorem weights{w} : weights {w} 42 = kernel{w} := by decide +kernel',file=f)
        print(f'theorem sum{w} : kernel{w}.sum = {w}^42 := by decide +kernel\nend AppendixB',file=f)

from pathlib import Path
from math import comb
ts=t
r=[0];i=[0];u,v=1,0
for m,t in enumerate(ts[1:],1):
    u,v=-u+15*v,-u-v
    a=t*m*comb(m-1,11)*8**(2043-m)
    r.append(u*a);i.append(v*a)
def smooth(x,w):
    a=w//2
    out=[0]*len(x)
    y=out[a]=sum(x[:w])
    for m in range(a+1,len(x)-a):
        y=out[m]=y+x[m+a]-x[m-a-1]
    return out
def rows(w):
    R=r;I=i
    for j in range(42): R,I=smooth(R,w),smooth(I,w)
    return [(k,R[k],I[k]) for k in range(850,1451,100)]


from pathlib import Path

refs={23:(1060054454,605595195,1060054557,605595132),25:(1060054423,605595188,1060054565,605595135),27:(1060054394,605595165,1060054577,605595141)}
for w,nums in refs.items():
    with (path/f'Quick{w}.lean').open('w') as out:
        print(f'import AppB.Interpolation\nimport AppB.Samples2043\nimport AppB.Weights{w}\nnamespace AppendixB\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0',file=out)
        keys=[]
        for m,u,v in rows(w):
            key=f'center{w}_{m}'
            keys.append(key)
            print(f'theorem {key} : smoothed b2043 {w} {m} = ({u},{v}) := by\n  unfold smoothed\n  rw [weights{w},sampleOK2043]\n  change dot kernel{w} yy{m+21*(w-1)} = _\n  decide +kernel',file=out)
        print(f'theorem quick{w} : line {w} {" ".join(map(str,nums))} b2043 := by\n  unfold line five six\n  rw [{",".join(keys)}]\n  unfold rounded near\n  decide +kernel\nend AppendixB',file=out)

print('All certificate source files written.')

