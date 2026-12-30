"""Replay the original weighted observations, not an asymptotic inference."""
from pathlib import Path
from math import log,pi,isqrt,fsum
from hashlib import sha256
import numpy as np

source=Path(__file__).with_name('zeros_rs_scan_T30000.npz')
assert sha256(source.read_bytes()).hexdigest()=='43ffa32dc03c745175e89524a396b92e1175a521b35cdc6020a9bff984d804d2'
with np.load(source,allow_pickle=False) as data:
    g=data['gammas']
assert np.all(np.diff(g)>0) and len(g)==35673
print('T,n,h,primes,mean_re,real_square,imaginary_energy,norm_square,via_sines')
total=0
for T,expected in zip((1875,3750,7500,15000),(.16106906,.16159074,.15901003,.16057902)):
    a=g[(g>T)&(g<2*T)];total+=len(a);x=a/T-1
    w=np.exp(4-1/(x*(1-x)));w/=sum(w);L=log(T/(2*pi))
    for h in (.45,.9):
        p=np.array([j for j in range(2,int(np.exp(h*L))+1) if all(j%k for k in range(2,isqrt(j)+1))])
        lp=np.log(p)
        z=np.concatenate([np.exp(-1j*np.outer(b,lp))@(lp/L/np.sqrt(p)) for b in np.array_split(a,1+len(a)//256)])
        raw=w@(z*z).real; im=w@z.imag**2;norm=w@abs(z)**2
        assert abs(norm-raw-2*im)<1e-12
        # Same ordinates and cutoff, independent trigonometric accumulation.
        wt=np.exp(-T*T/((a-T)*(2*T-a)));y=np.zeros_like(a)
        for q in p:
            y+=np.sin(a*log(q))*(log(q)/L/q**.5)
        val=fsum(wt*y*y)/fsum(wt)
        assert abs(im-val)<1e-10
        if h==.9: assert abs(im-expected)<5.1e-9
        print(T,len(a),h,len(p),*(f'{v:.8f}' for v in [(w@z).real,raw,im,norm,val]),sep=',')
assert total==34269
