#!/usr/bin/env python3
"""Exact rank-one complement polynomial and common-population robustness.
No ancillary Python is imported or executed. All deciding arithmetic is rational.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib, json, tarfile, os

if not os.environ.get('XU_SOURCE'):
    raise SystemExit('Set XU_SOURCE to the SHA-checked Xu v3 .tgz archive')
ARCH=Path(os.environ['XU_SOURCE'])
if ARCH.suffix != '.tgz':
    raise SystemExit('XU_SOURCE must name a .tgz archive')
SHA='e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4'
MEMBER='anc/p9a/scratch/refit16.json'
PAIRS=[(i,j) for i in range(8) for j in range(i+1)]
ODD=[(i,j) for i,j in PAIRS if i!=j]
CENTER=list(map(Q,['1','-.74809696','2.16447650','.05553651','1.12709939','1.05605848','1.16408824','-.48139732']))

def dot(a,b): return sum((x*y for x,y in zip(a,b,strict=True)),Q(0))
def squared(a): return dot(a,a)
def factors(b,k): return [[Q(z,b['den']) for z in row] for row in b['dual'][k]]
def eval_poly(B,N,I,lam,re,im,qr,qi):
    wr=[re[i]*re[j]-im[i]*im[j] for i,j in PAIRS]+[qr]
    wi=[re[i]*im[j]+im[i]*re[j] for i,j in PAIRS]+[qi]
    x=[re[i]*re[j]+im[i]*im[j] for i,j in PAIRS]
    y=[im[i]*re[j]-re[i]*im[j] for i,j in ODD]
    parts=[sum((dot(row,wr)**2+dot(row,wi)**2 for row in B),Q(0)),
           sum((dot(row,x)**2 for row in N),Q(0)),
           sum((dot(row,y)**2 for row in I),Q(0)),-lam*qr]
    return sum(parts,Q(0)),parts

def robustness(N,rho):
    # |v_i-c_i|<=rho in C, with v_0=c_0=1 exactly.
    ds=[Q(0)]+[rho]*7
    err=[abs(CENTER[i])*ds[j]+abs(CENTER[j])*ds[i]+ds[i]*ds[j] for i,j in PAIRS]
    xc=[CENTER[i]*CENTER[j] for i,j in PAIRS]
    return sum((max(abs(dot(row,xc))-dot(list(map(abs,row)),err),Q(0))**2 for row in N),Q(0))

def reject(fn):
    try: fn()
    except AssertionError: return True
    raise AssertionError('changed control survived')
def require(a,b): assert a>=b

def main():
    if hashlib.sha256(ARCH.read_bytes()).hexdigest()!=SHA:
        raise SystemExit('archive SHA256 mismatch')
    with tarfile.open(ARCH) as ar: raw=ar.extractfile(MEMBER).read()
    d=json.loads(raw);b=d['base'];B,N,I=[factors(b,k) for k in (1,4,6)]
    lam=Q(b['signs'][0],b['den']);beta=Q(b['signs'][1],b['den'])
    assert [len(B),len(N),len(I)]==[9,12,10]
    assert all(len(row)==37 for row in B)
    assert all(len(row)==36 for row in N)
    assert all(len(row)==28 for row in I)
    assert d['R'][0]==[d['den']]+[0]*16
    assert lam==Q(88394823289,50000000000) and beta==Q(1,10**12)
    z=[Q(0)]*8
    p,parts=eval_poly(B,N,I,lam,CENTER,z,Q(0),Q(0))
    assert Q(0)<p<Q(1,100000)
    rho=Q(1,10**6);low=robustness(N,rho)
    assert low>Q(1,250000)
    # A full complex rank-one point and nonreal q, not an anonymous covariance.
    vr=[CENTER[i]+(Q(0) if i==0 else (-1)**i*rho/3) for i in range(8)]
    vi=[Q(0)]+[rho/4]*7
    nonreal,_=eval_poly(B,N,I,lam,vr,vi,-Q(1,1000),Q(1,2000))
    assert nonreal>=low
    # Changed region: a radius enlarged a million-fold destroys this certificate.
    control=reject(lambda:require(robustness(N,Q(1)),Q(1,10**7)))
    # Check the two PSD reshuffles directly on an actual nonreal rank-one vector.
    def mul(i,j):return (vr[i]*vr[j]-vi[i]*vi[j],vr[i]*vi[j]+vi[i]*vr[j])
    def realpair(i,j,k,l):
        a,c=mul(i,j);u,v=mul(k,l);return a*u+c*v
    for i,j in PAIRS:
        for k,l in PAIRS:
            lhs=(vr[i]*vr[j]+vi[i]*vi[j])*(vr[k]*vr[l]+vi[k]*vi[l])
            assert lhs==(realpair(i,l,j,k)+realpair(i,k,j,l))/2
    for i,j in ODD:
        for k,l in ODD:
            lhs=(vi[i]*vr[j]-vr[i]*vi[j])*(vi[k]*vr[l]-vr[k]*vi[l])
            assert lhs==(realpair(i,l,j,k)-realpair(i,k,j,l))/2
    print(json.dumps({'archive_sha256':SHA,'member_sha256':hashlib.sha256(raw).hexdigest(),
        'evidence':'exact rational polynomial, identity checks and local lower certificate',
        'center_complement_polynomial':str(p),'center_complement_decimal':float(p),
        'center_parts_decimal':list(map(float,parts)),'complex_box_radius':str(rho),
        'box_lower_exact':str(low),'box_lower_decimal':float(low),
        'safe_box_lower':'1/250000','changed_radius_rejected':control,
        'nonreal_point_pass':True,'reshuffle_identities':36**2+28**2,
        'global_lower_bound_proved':False,'full_gram_feasibility_proved':False,
        'arithmetic_density_bound_improved':False},indent=2,sort_keys=True))
if __name__=='__main__':main()
