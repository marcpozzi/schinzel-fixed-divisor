"""Evaluate the actual patched integral form over the entire ternary simplex at p=3.

This checker uses the JSON formula and ordinary polynomial multiplications.
It does not discard any off-chart term or use the split-average digit test.
"""
import json
from math import factorial,gcd
from pathlib import Path
from itertools import product

import numpy as np


def verify(path):
    data=json.loads(path.read_text())
    p,d=data['p'],data['degree']
    assert p==3
    t=p*(p+1)
    k=t+p
    mod=p**(k+2)
    pts=np.array([(a,b,c) for a in range(d+1)
                  for b in range(d+1-a) for c in range(d+1-a-b)],dtype=np.int64).T
    arr=lambda x: np.asarray(x,dtype=np.int64)
    one=np.ones(pts.shape[1],dtype=np.int64)
    F=0*one
    for normals in data['split_products']:
        a=one.copy()
        for n in normals:
            a=(a*(arr(n)@pts))%mod
        F=(F+a)%mod
    initial=F.copy()
    Pu=arr([a for a in product(range(p),repeat=3)
            if next((v for v in a if v),0)==1])
    for chart in data['charts']:
        x=arr(chart['center'])
        pivot=np.flatnonzero(x)[0]
        U=pts[pivot]
        B,C=[v-x[i]*U for i,v in enumerate(pts) if i!=pivot]
        nonincident=Pu[(Pu@x)%p!=0]
        sep_unit=1
        for a in nonincident:
            sep_unit*=pow(int(a@x),p,p)
        R=[]
        for V in (B,C):
            r=one.copy()
            for a in nonincident:
                for h in range(p):
                    r=r*(a@pts+p*h*V)%mod
            R.append(r)
        rising=[]
        for V in (B,C):
            row=[one]
            for h in range(t):
                row.append(row[-1]*(V-p*h*U)%mod)
            rising.append(row)
        up=[one]
        for _ in range(t):up.append(up[-1]*U%mod)
        for i,j,coefficient in chart['newton']:
            vi,vj=i//p,j//p
            E=k-i-j-vi-vj
            unit=(coefficient*pow(sep_unit*(factorial(i)//p**vi)*(factorial(j)//p**vj),-1,p))%p
            corr=(R[int(i<j)]*rising[0][i])%mod*rising[1][j]%mod
            corr=corr*up[t-i-j]%mod
            F=(F-(unit*p**E%mod)*corr)%mod
    gid=lambda r: gcd(mod,*(int(i) for i in r))
    assert gid(initial)==p**k
    assert gid(F)==p**(k+1), gid(F)
    witness=tuple(pts[:,np.flatnonzero(F)[0]])
    print(f'{len(F)} full ternary simplex values: initial valuation {k}, final exact valuation {k+1}, first sharp triple {witness}')


if __name__=='__main__':
    verify(Path(__file__).with_name('p3-patched.json'))
