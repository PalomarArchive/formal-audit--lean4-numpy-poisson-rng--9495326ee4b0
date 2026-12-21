"""Independent floating-point stress checks of envelope inequalities.
No imports of the proof arithmetic. This is a diagnostic, not a certificate.
"""
import numpy as np
from scipy.special import gammaln
from scipy.optimize import differential_evolution

def test(y,shift,sign,offset,mode):
    t,s=y
    lam=1/t**2
    b=.931+2.53/t
    a=.02483*b-.059
    inv=1.1239+1.1328/(b-3.4)
    v=.9277-3.6224/(b-2)
    k=lam+shift+sign*(.5-s)*(b+2*a/s)-offset
    if k<0:return -1
    logh=np.log((b+a/s**2)/inv)-lam+k*np.log(lam)-gammaln(k+1)
    if mode=="high":return logh
    if mode=="low":return np.log(v)-logh
    return logh-np.log(s)

def check():
    for c in (.444989,.445,.455343):
        for sign,off,mode,box in [(1,1,'high',[(.12,1/np.sqrt(10)),(.048,.085)]),
             (-1,0,'high',[(.01,.18),(.076,.12)]),
             (-1,1,'low',[(.05,.31),(.07,.085)]),
             (1,1,'outer',[(.01,1/np.sqrt(10)),(.004,.013)])]:
            r=differential_evolution(lambda x:-test(x,c,sign,off,mode),box,
                                     seed=330,polish=False,tol=1e-7,maxiter=150)
            print(c,sign,off,mode,"log margin",r.fun)
            assert r.fun>0
if __name__=='__main__':check()
