"""Independent exact checks of the finite model, using only Python's standard library."""
from fractions import Fraction as F
from itertools import product
from math import comb
from decimal import Decimal as D,localcontext
import shuffled_bell as alg

def exact_lag_law(n,L,p):
    vals=[F(0)]*(n+1)
    for x in product((0,1),repeat=n):
        w=sum(x[i]!=x[i-L] for i in range(L,n))
        vals[sum(x)]+=p**w*(1-p)**(n-L-w)/(1<<L)
    assert sum(vals)==1
    return vals

def by_words(n,m,pw):
    law=[F(0)]*(m+1)
    for x in product((0,1),repeat=n):
        w=sum(x)
        d=sum(x[2*i]!=x[2*i+1]for i in range(m))
        law[d]+=pw[w]/comb(n,w)
    return law

def bern(q,n,j):return comb(n,j)*q**j*(1-q)**(n-j)

def direct_win_prob(m,k,d,prob0,prob1):
    return sum(bern(prob1,d,i)*bern(prob0,m-d,j) for i in range(d+1)
       for j in range(m-d+1) if i+j>=k)

def main():
    count=0
    with localcontext()as ctx:
        ctx.prec=60
        p=F(1,4);c0=F(3,4);c1=F(9,16)
        coeff=[(alg.rat(c0),alg.rat(1-c0)),(alg.rat(c1),alg.rat(1-c1))]
        tol=F(1,10**50)
        for N in range(2,11):
            for L in sorted({1,min(3,N),N}):
                pw=exact_lag_law(N,L,p)
                wf=alg.weights(N,L,p)
                assert all(F(v)==u for v,u in zip(wf,pw))
                for m in range(1,1+N//2):
                    dist=by_words(N,m,pw)
                    pf=[u/comb(N,w)for w,u in enumerate(wf)]
                    for _ in range(N-2*m):pf=[a+b for a,b in zip(pf,pf[1:])]
                    dv=alg.disagreement(pf,m)
                    assert len(dv)==len(dist) and max(abs(F(a)-b)for a,b in zip(dv,dist))<tol
                    for k in range(0,m+1):
                        model=sum(r*direct_win_prob(m,k,d,c0,c1)for d,r in enumerate(dist))
                        answer=alg.power(m,k,dv,coeff,p)[0]
                        assert abs(F(answer)-model)<tol
                        count+=1
    assert alg.trials(4096,8)==1091 and alg.critical(1091)[0]==864
    print(count,'direct finite-word and two-binomial cases passed')
if __name__=='__main__':main()
