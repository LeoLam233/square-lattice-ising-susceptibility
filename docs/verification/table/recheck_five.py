#!/usr/bin/env python3
"""Exact integer cross-check of the finite comparison in short Appendix B.
Not used by Lean. The source b-file is unmodified; accepts a local pathname.
All interpolation and smoothing are exact. Only the final displayed values
are rounded, with strict rational and integer-square certificates."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb,prod,isqrt
from pathlib import Path
from sys import argv
import json
db=Path(argv[1]); raw=db.read_bytes(); digest=sha256(raw).hexdigest()
assert digest=='0817490117b9241730e1bb2ff33583c41a3d6402980d5dad3428759c2ff3fc0b'
pairs=[tuple(map(int,x.split())) for x in raw.splitlines()]
assert [i for i,a in pairs]==list(range(2044))
X=[a for i,a in pairs]
N=2043
s=10**8
def digits(x,root=1):
    # Nearest integer to 10^8 x sqrt(root); ties are unnecessary and disallowed.
    y=abs(x)*s; a=y.numerator; b=y.denominator
    r=isqrt((4*root*a*a)//(b*b)); d=(r+1)//2
    assert (2*d-1)*b<0 or ((2*d-1)*b)**2 < 4*root*a*a
    assert 4*root*a*a < ((2*d+1)*b)**2
    return ('-' if x<0 else '')+f'{d//s}.{d%s:08d}'
def lagrange(m):
    # m 2^m [s^m] X = [v^(m-1)] X'(v) (1-v^2)^m.
    b=1; total=0
    for i in range((m-1)//2+1):
        j=m-2*i; total+=b*j*X[j]
        b=-(b*(m-i)//(i+1))
    assert total % m == 0
    return total//m
def smooth(x,w):
    y=[0]*len(x); a=w//2; t=sum(x[:w]); y[a]=t
    for i in range(a+1,len(x)-a):
        t+=x[i+a]-x[i-a-1]; y[i]=t
    return y
def intercept(y,idx):
    return sum(y[m]*prod(F(m,m-j) for j in idx if j!=m) for m in idx)
# Q(sqrt(-15)) represented by integer pairs, common denominator 8^N.
R=[0]; I=[0]; u,v=1,0
for m in range(1,N+1):
    u,v=-u+15*v,-u-v
    t=lagrange(m)
    b=m*comb(m-1,11)*t*8**(N-m)
    R.append(b*u); I.append(b*v)
print('OEIS A002906 b-file',digest, 'degrees 0..2043')
print('width degree real imag')
ref={(23,5):('10.60054454','6.05595195'),(23,6):('10.60054557','6.05595132'),
     (25,5):('10.60054423','6.05595188'),(25,6):('10.60054565','6.05595135'),
     (27,5):('10.60054394','6.05595165'),(27,6):('10.60054577','6.05595141')}
cert=[]
for w in [23,25,27]:
    r=R; i=I
    for _ in range(42): r,i=smooth(r,w),smooth(i,w)
    for d in [5,6]:
        idx=list(range(1450-d*100,1451,100))
        assert idx[0]>42*(w//2)+11 and idx[-1]+42*(w//2)<=N
        den=8**N*w**42
        a,b=intercept(r,idx)/den,intercept(i,idx)/den
        pair=(digits(a),digits(b,15))
        cert.append(dict(w=w,d=d,idx=idx,re=str(a),im_div_sqrt15=str(b),rounded=pair))
        print(w,d,*pair,flush=True)
        assert pair==ref[w,d]
if len(argv)>2: Path(argv[2]).write_text(json.dumps(cert,indent=2)+'\n')
print('PASS: all 12 components, exact rounding.')
