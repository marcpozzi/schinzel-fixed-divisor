"""Verify the integral patched form on three full degree-d affine simplices.

Keep exact valuations (capped for zero) and unit parts modulo p²; every
individual summand is checked to have valuation at least the split exponent.
No terms are dropped by deciding whether an input belongs to a patch.
"""
import argparse
import json
from itertools import product
from math import factorial
from pathlib import Path

import numpy as np


def check(path):
    data=json.loads(path.read_text())
    p,d=data['p'],data['degree']
    t=p*(p+1)
    k=t+p
    q=p*p
    tri=[(i,j) for i in range(d+1) for j in range(d+1-i)]
    pts=np.array([(1,i,j) for i,j in tri]+[(i,1,j) for i,j in tri]+
                 [(i,j,1) for i,j in tri],dtype=np.int64).T
    one=np.ones(pts.shape[1],dtype=np.int32)
    zero=one*0
    def valuation(arr):
        arr=arr.copy()
        val=zero.copy()
        val[arr==0]=k+2
        active=(arr!=0)&(arr%p==0)
        while active.any():
            arr[active]//=p
            val[active]+=1
            active=(arr!=0)&(arr%p==0)
        return val,(arr%q).astype(np.int32)
    def mul(s,t):
        return s[0]+t[0],s[1]*t[1]%q
    def accumulate(f, exponent, units, sign=1):
        assert exponent.min()>=k
        low=(exponent<k+2)
        if low.any():
            f[low]+=sign*np.where(exponent[low]==k,units[low],p*units[low])
        return f
    blank=zero,one
    F=zero.copy()
    for prodvec in data['split_products']:
        s=blank
        for n in prodvec:
            s=mul(s,valuation(np.array(n)@pts))
        accumulate(F,*s)
    assert np.any(F%p)
    normals=np.array([a for a in product(range(p),repeat=3)
                      if next((v for v in a if v),0)==1])
    for chart in data['charts']:
        x=np.array(chart['center'])
        pivot=np.flatnonzero(x)[0]
        U=pts[pivot]
        B,C=[col-x[i]*U for i,col in enumerate(pts) if i!=pivot]
        lines=normals[(normals@x)%p!=0]
        sep_unit=1
        for n in lines:sep_unit=sep_unit*pow(int(n@x),p,p)%p
        R=[]
        for V in B,C:
            r=blank
            for n in lines:
                v=n@pts
                for h in range(p):r=mul(r,valuation(v+p*h*V))
            R.append(r)
        rising=[]
        for V in B,C:
            row=[blank]
            for h in range(t):row.append(mul(row[-1],valuation(V-p*h*U)))
            rising.append(row)
        vu=valuation(U)
        up=[blank]
        for _ in range(t):up.append(mul(up[-1],vu))
        for i,j,c in chart['newton']:
            E=k-i-j-i//p-j//p
            coef=c*pow(sep_unit*(factorial(i)//p**(i//p))*(factorial(j)//p**(j//p)),-1,p)%p
            a,b=rising[0][i],rising[1][j]
            r,u=R[int(i<j)],up[t-i-j]
            v=r[0]+u[0]+a[0]+b[0]+E
            assert v.min()>=k
            active=v<k+2
            if active.any():
                unit=coef*r[1][active]*u[1][active]%q*a[1][active]%q*b[1][active]%q
                F[active]-=np.where(v[active]==k,unit,p*unit)
    assert (F%p==0).all()
    first=np.flatnonzero(F%q)
    assert len(first)>0
    print(f'p={p}: {len(pts.T)} affine simplex values on three charts, '
          f'exact exponent {k+1}, sharp at {tuple(int(a) for a in pts[:,first[0]])}.')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('path',type=Path)
    check(ap.parse_args().path)
