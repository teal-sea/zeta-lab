#!/usr/bin/env python3
"""Floating scout only. Read ancillary JSON as data, never import its code."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import json,tarfile,hashlib
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
if not os.environ.get('XU_SOURCE'):
    raise SystemExit('Set XU_SOURCE to the SHA-checked Xu v3 .tgz archive')
ARCH=Path(os.environ['XU_SOURCE'])
if ARCH.suffix != '.tgz':
    raise SystemExit('XU_SOURCE must name a .tgz archive')
if hashlib.sha256(ARCH.read_bytes()).hexdigest()!='e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4':
    raise SystemExit('archive SHA256 mismatch')
with tarfile.open(ARCH) as a:
 b=json.load(a.extractfile('anc/p9a/scratch/refit16.json'))['base']
d=b['den']; pairs=[(i,j) for i in range(8) for j in range(i+1)]; odd=[(i,j) for i,j in pairs if i!=j]
B,N,I=[np.asarray(b['dual'][j],dtype=float)/d for j in [1,4,6]]
lam=b['signs'][0]/d

def residual(t):
 v=np.r_[1,t[:7]+1j*t[7:14]];q=-t[14]**2
 w=np.r_[[v[i]*v[j] for i,j in pairs],q]
 x=np.array([(v[i]*v[j].conjugate()).real for i,j in pairs])
 y=np.array([(v[i]*v[j].conjugate()).imag for i,j in odd])
 z=B@w
 return np.r_[z.real,z.imag,N@x,I@y,np.sqrt(lam)*t[14]]
rng=np.random.default_rng(20261230); out=[]
for j in range(8):
 t=np.zeros(15) if j==0 else rng.normal(size=15)*.4
 sol=least_squares(residual,t,max_nfev=500,ftol=1e-12,gtol=1e-12,xtol=1e-12)
 out.append({'cost':float(sol.fun@sol.fun),'v_real':sol.x[:7].tolist(),'v_imag':sol.x[7:14].tolist(),'q':float(-sol.x[14]**2),'nfev':sol.nfev})
print(json.dumps({'grade':'floating scout, not a lower certificate','norms':[float(np.linalg.norm(z)) for z in [B,N,I]],'scouts':out},indent=2))
