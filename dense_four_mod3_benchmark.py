"""Private numerical demonstration; no formal or empirical-device claim.
Exact model: modulo-three law is finite inverse DFT of the population
characteristic function. All arithmetic below is floating point."""
import numpy as np
from itertools import combinations, product
D=4; ED=list(combinations(range(D),2)); M=3**(D-1)
GRID=np.array(list(product(range(3),repeat=D-1)),int)
FREQ=np.where(GRID==2,-1,GRID)
FREQ=np.column_stack((FREQ,-FREQ.sum(axis=1)))
VALID=np.abs(FREQ[:,-1])<=1
ANG=np.column_stack((2*np.pi*GRID/3,np.zeros(M)))
MASK=np.cos((ANG[:,:,None]-ANG[:,None,:])/2)
def signs(x,y): return np.array([1,1,1,1,x,y],float) # ED: 01,02,03,12,13,23
def build(a,s):
    K=np.eye(D)
    for (i,j),v,z in zip(ED,a,s): K[i,j]=K[j,i]=v*z
    return K
def solve(w,s):
    a=np.full(len(ED),.08)
    def eval_(a,full=False):
        if np.min(a)<=0: return None
        K=build(a,s)
        try: L=np.linalg.cholesky(K)
        except np.linalg.LinAlgError:return None
        f=-2*np.log(np.diag(L)).sum()-2*np.dot(w,np.log(a))
        if not full:return f
        G=np.linalg.inv(K)
        grad=np.array([-2*s[k]*G[i,j]-2*w[k]/a[k] for k,(i,j) in enumerate(ED)])
        H=np.array([[2*s[k]*s[l]*(G[i,p]*G[j,q]+G[i,q]*G[j,p]) for l,(p,q) in enumerate(ED)] for k,(i,j) in enumerate(ED)])
        H+=np.diag(2*w/a**2)
        W=np.array([-K[i,j]*G[i,j] for i,j in ED])
        return f,K,G,grad,H,W
    for it in range(100):
        f,K,G,grad,H,W=eval_(a,True)
        if np.max(np.abs(W-w))<2e-10:return K,np.max(np.abs(W-w))
        step=np.linalg.solve(H,-grad)
        rate=1.
        for _ in range(70):
            n=a+rate*step; fn=eval_(n)
            if fn is not None and fn<=f+1e-4*rate*np.dot(grad,step)+1e-13:
                a=n;break
            rate*=.5
        else: raise RuntimeError("line search")
    raise RuntimeError("no convergence")
def gridval(K):
    return np.linalg.det(K)/np.linalg.det(K[None,:,:]*MASK)
def mdft(x):return (np.fft.fftn(x.reshape((3,)*3))/M).ravel().real
def data(w,x,y):
    K,res=solve(w,signs(x,y));phi=gridval(K)
    p=mdft(phi)
    assert p.min()>-2e-13 and abs(p.sum()-1)<2e-13
    p=np.maximum(p,0);p/=p.sum()
    a=mdft(1/phi)
    assert np.max(np.abs(a[~VALID]))<1e-12
    what=estimate_w(a)
    assert np.max(np.abs(what-w))<1e-9
    assert classify(what,a)==(x,y)
    return K,p,res,phi.min(),contrast(what,a)
def estimate_w(a):
    return 2*np.array([np.dot(a[VALID], FREQ[VALID,i]*FREQ[VALID,j]) for i,j in ED])
def contrast(w,a):
    return np.array([w[1]*w[4]+w[2]*w[3]-16*a[np.ravel_multi_index((1,1,2),(3,)*3)],
                     w[0]*w[5]+w[2]*w[3]-16*a[np.ravel_multi_index((1,2,1),(3,)*3)],
                     w[0]*w[5]+w[1]*w[4]-16*a[np.ravel_multi_index((1,2,2),(3,)*3)]])
def classify(w,a):
    r=contrast(w,a)
    return max(product((-1,1),repeat=2),key=lambda xy:np.dot(r,np.array([xy[0],xy[1],xy[0]*xy[1]])))
def fit_from_counts(counts,N):
    p=counts/N
    phi=(M*np.fft.ifftn(p.reshape((3,)*3))).ravel().real
    # Conservative known compact W box [0.04,1] gives floor (4/(4+12))^4.
    floor=(D/(D+2*6))**D
    a=mdft(1/np.maximum(phi,floor/2))
    w=np.clip(estimate_w(a),.04,1)
    x,y=classify(w,a)
    K,res=solve(w,signs(x,y))
    return w,x,y,K,res
def infidelity(K,H):
    _,a=np.linalg.slogdet(K);_,b=np.linalg.slogdet(H);_,m=np.linalg.slogdet((K+H)/2)
    return max(0.,-np.expm1((a+b)/2-m))
def run():
    rng=np.random.default_rng(20261224)
    ws=[np.array([.12,.15,.18,.10,.14,.16]),np.array([.42,.35,.51,.30,.45,.38])]
    for w in ws:
        ds=[(x,y,*data(w,x,y)) for x,y in product((-1,1),repeat=2)]
        print("W",w.tolist(),"max residual",max(a[4] for a in ds),"min Phi",min(a[5] for a in ds),"min coefficient contrast",min(np.min(np.abs(a[6])) for a in ds),flush=True)
        for N in (1000,10000,100000):
            right=0; errs=[]; ferr=[]; fcorrect=[]; invalid=0
            for x,y,K,p,*_ in ds:
                for _ in range(40):
                    try:ww,xx,yy,H,res=fit_from_counts(rng.multinomial(N,p),N)
                    except RuntimeError: invalid+=1;continue
                    ok=(x,y)==(xx,yy);right+=ok
                    errs.append(np.linalg.norm(ww-w))
                    loss=infidelity(K,H); ferr.append(loss)
                    if ok:fcorrect.append(loss)
            print("N",N,"correct",right,"/160","solver_fail",invalid,"mean_w_l2",np.mean(errs),"mean_normalized_infidelity",np.mean(ferr),"correct_class_infidelity",np.mean(fcorrect) if fcorrect else None,flush=True)
if __name__=="__main__":run()
