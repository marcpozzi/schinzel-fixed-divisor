"""Check the uniform split-average lifting criterion in ordinary base-p digits."""
import argparse
import json
from pathlib import Path
from itertools import product
from math import comb,prod

import numpy as np


def build(prime):
    p=prime
    points=[v for v in product(range(p),repeat=3) if next((x for x in v if x),0)==1]
    pad=lambda v: np.array(v,dtype=np.int64)
    linear,constant=next((b,c) for b,c in product(range(p),repeat=2) if
                           all((j**3+b*j+c)%p for j in range(p)))
    def mult(u,v):
        a=[0]*5
        for i,s in enumerate(u):
            for j,t in enumerate(v): a[i+j]+=s*t
        for i in (4,3):
            a[i-3]-=constant*a[i]
            a[i-2]-=linear*a[i]
        return pad([i%p for i in a[:3]])
    P=pad(points)
    factors=[]
    for lam in [(0,1,j) for j in range(p)]+[(0,0,1)]:
        normals=[]
        for a in P:
            b=mult(a,lam)
            exceptional=P[((P@a % p)==0)&((P@b % p)==0)]
            assert len(exceptional)==1
            x=exceptional[0]
            n=a.copy()
            pivot=np.flatnonzero(x)[0]
            n[pivot] -= p*((n@x)//p % p)
            assert n@x%(p*p)==0
            normals.extend(n+p*pow(j,p,p**2)*b for j in range(p))
        factors.append(pad(normals))
    return P,factors


def newton(f,p):
    # Successively apply the forward-difference transform along four digit axes.
    M=np.array([[(-1)**(a-b)*comb(a,b)%p if b<=a else 0
                 for b in range(p)] for a in range(p)],dtype=np.int64)
    for axis in range(4):
        f=np.moveaxis(np.tensordot(M,f,axes=([1],[axis]))%p,0,axis)
    return f


def test(p, output=None):
    P,forms=build(p)
    digits=np.indices((p,)*4).reshape(4,-1)
    target=p*p+2*p
    rare=0
    data=dict(p=p, degree=p*(p*p+p+1), split_products=[n.tolist() for n in forms], charts=[])
    for x in P:
        axes=[i for i in range(3) if i!=np.flatnonzero(x)[0]]
        points=np.tile(x[:,None],(1,p**4))
        for k,axis in enumerate(axes):
            points[axis] += p*digits[k]+p*p*digits[k+2]
        defect=np.zeros(p**4,dtype=np.int64)
        for normals in forms:
            residues=(normals@x)%p
            constant=prod(map(int,residues[residues!=0])) % p
            terms=normals[residues==0]@points % p**3
            hit1=terms%p==0
            hit2=terms%(p*p)==0
            zeros=terms==0
            debt=hit1.sum(axis=0)+hit2.sum(axis=0)+zeros.sum(axis=0)
            assert debt.min()>=target
            terms=np.where(hit2,terms//(p*p),np.where(hit1,terms//p,terms))%p
            unit=np.full(p**4,constant,dtype=np.int64)
            for row in terms:
                unit=unit*row%p
            defect=(defect+np.where(debt==target,unit,0))%p
        coeffs=newton(defect.reshape((p,)*4),p)
        if output:
            data["charts"].append(dict(center=x.tolist(), newton=[
                [int(a+p*c),int(b+p*d),int(coeffs[a,b,c,d])]
                for a,b,c,d in np.argwhere(coeffs)]))
        for a,b,c,d in np.argwhere(coeffs):
            assert c+d <= p-1, (p,x,a,b,c,d)
            if c+d==p-1:
                assert a+b<=p,(p,x,a,b,c,d)
                rare+=int(a+b==p)
    if output:
        Path(output).write_text(json.dumps(data,separators=(",",":"))+"\n")
    print(f'p={p}: exact integral split-average residues on {len(P)*p**4} points; all Newton support bounds pass; {rare} terms at the boundary.')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prime',type=int,choices=[3,5,7,11,13],default=3)
    ap.add_argument("--output",help="write exact polynomial assembly data in JSON")
    opt=ap.parse_args()
    test(opt.prime,opt.output)
