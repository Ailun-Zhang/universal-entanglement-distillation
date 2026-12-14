#!/usr/bin/env python3
"""Matched shuffled vs ordered Bell-test powers for the delayed binary phase model.
Only Python standard library. All data are predictions of the model, not laboratory data.
Directed decimal rounding below encloses exact probabilities. Run with Python 3.10+.
"""
from decimal import Decimal as D, ROUND_FLOOR, ROUND_CEILING, localcontext
from fractions import Fraction as F
from math import isqrt,comb
from functools import lru_cache
from collections import Counter
import argparse,csv,json
from pathlib import Path

R=frozenset([0,1,2,4,5,8,10])
H=14
ZERO,ONE=D(0),D(1)

def trials(N,h):
    return sum(t%15 in R and (t+h)%15 not in R for t in range(N-h))

@lru_cache(None)
def critical(m):
    # Exact two-sided role alignment is fixed. Reject only the upper win tail.
    mass=0
    for w in range(m,-1,-1):
        add=comb(m,w)*3**w
        if 100*H*(mass+add)>4**m:
            return w+1,F(mass,4**m)
        mass+=add
    raise ArithmeticError()

def rat(x): return D(x.numerator)/D(x.denominator)

@lru_cache(None)
def lane(n,p):
    # integer numerator with denominator 2*q^(n-1)
    x,y=p.numerator,p.denominator-p.numerator
    a,b=[1,0],[0,1]
    for _ in range(n-1):
        a,b=([y*u+x*v for u,v in zip(a,b)]+[0],[0]+[x*u+y*v for u,v in zip(a,b)])
    s=[u+v for u,v in zip(a,b)];d=2*p.denominator**(n-1)
    assert sum(s)==d and s[::-1]==s
    return s,d

def conv(a,b):
    if len(a)<len(b):a,b=b,a
    c=[ZERO]*(len(a)+len(b)-1)
    for i,v in enumerate(b):
        for j,u in enumerate(a):
            c[i+j]+=u*v
    return c

def square(a):
    c=[ZERO]*(2*len(a)-1)
    for i,v in enumerate(a):
        c[2*i]+=v*v
        double=v+v
        for j in range(i):
            c[i+j]+=double*a[j]
    return c

def weights(N,L,p):
    # Independent fair-initialized lanes. Combine equal-length lanes by squaring.
    total=[ONE]
    for n,k in Counter((N-1-j)//L+1 for j in range(L)).items():
        s,d=lane(n,p);a=[D(u)/D(d) for u in s]
        while k:
            if k%2:total=conv(total,a)
            k//=2
            if k:a=square(a)
    assert len(total)==N+1
    return total

def disagreement(pf,m):
    # pf(i) is the probability of one fixed word of weight i on 2m endpoint slots.
    # At d, remaining center index is d and its coefficient counts all
    # same-sign completions of the other m-d edges with d forced negative bits.
    vals=pf[:];dist=[ZERO]*(m+1)
    for d in range(m,-1,-1):
        dist[d]=D((1<<d)*comb(m,d))*vals[d]
        if d:vals=[x+y for x,y in zip(vals,vals[2:])]
    return dist

def prob_coeff(v,upper):
    # success and failure are separately rounded outwards.
    base=10**68
    root=isqrt(2*base**2)
    lo,hi=F(root,base),F(root+1,base)
    ws=hi if upper else lo;fl=lo if upper else hi
    return [(rat(F(1,2)+ws*a/8),rat(F(1,2)-fl*a/8)) for a in (v+v*v,v-v*v)]

def step(x,win,loss):
    return [x[0]*win]+[a*win+b*loss for a,b in zip(x[1:],x)]

def sumpos(x):return sum(x,ZERO)

def power(m,k,distr,coeff,p):
    if k>m:return ZERO,ZERO
    # Fail-count cutoff. C[r][j] = P(at most j failures among r equal-sign edges).
    l=m-k
    c=[[ONE]*(l+1)]
    for _ in range(m):c.append(step(c[-1],*coeff[0]))
    # z[j] is P(exactly j failures on the d disagreeing edges).
    z=[ONE]+[ZERO]*l
    ans=ZERO
    for d,weight in enumerate(distr):
        ans+=weight*sumpos(a*b for a,b in zip(z,reversed(c[m-d])))
        if d<m:z=step(z,*coeff[1])
    # True lag in ordered record, with independent innovations.
    wx=rat(1-p)*coeff[0][0]+rat(p)*coeff[1][0]
    fx=rat(1-p)*coeff[0][1]+rat(p)*coeff[1][1]
    z=[ONE]*(l+1)
    for _ in range(m):z=step(z,wx,fx)
    return ans,z[l]

def one_pass(N,L,p,v,upper,precision):
    with localcontext() as ctx:
        ctx.prec=precision
        ctx.rounding=ROUND_CEILING if upper else ROUND_FLOOR
        pw=weights(N,L,p)
        pf=[a/D(comb(N,i))for i,a in enumerate(pw)]
        coeff=prob_coeff(v,upper)
        ns=Counter(trials(N,h)for h in range(1,H+1))
        rows={}
        for m in sorted(ns,reverse=True):
            while len(pf)>2*m+1:pf=[a+b for a,b in zip(pf,pf[1:])]
            assert len(pf)==2*m+1
            distr=disagreement(pf,m)
            k,null=critical(m)
            bad,good=power(m,k,distr,coeff,p)
            rows[m]=dict(shuffled=bad,ordered_if_true_lag=good,total=sumpos(distr))
        return rows,sumpos(D(n)*rows[m]['shuffled']for m,n in ns.items())

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=4096)
    p.add_argument('--lag',type=int,default=8)
    p.add_argument('--flip',type=F,default=F(1,50))
    p.add_argument('--visibility',type=F,default=F(19,20))
    p.add_argument('--precision',type=int,default=38)
    p.add_argument('--output',type=Path,default=Path('results'))
    a=p.parse_args()
    N,L,p,v=a.n,a.lag,a.flip,a.visibility
    assert 1<=L<=H and N>=100 and 0<p<F(1,2)and 0<=v<=1 and a.precision>=24
    lo,lower=one_pass(N,L,p,v,False,a.precision)
    hi,upper=one_pass(N,L,p,v,True,a.precision)
    rows=[]
    for h in range(1,H+1):
        m=trials(N,h);k,plocal=critical(m)
        assert lo[m]['total']<=1<=hi[m]['total']
        row=dict(h=h,trials=m,required_wins=k,local_pointwise_tail=str(rat(plocal)))
        for which in ('ordered_if_true_lag','shuffled'):
            if which=='ordered_if_true_lag'and h!=L:continue
            assert ZERO<=lo[m][which]<=hi[m][which]
            row[which+'_lower']=str(lo[m][which])
            row[which+'_upper']=str(hi[m][which])
        rows.append(row)
    # Exact mean squared sign, including all boundary terms.
    rho=1-2*p
    a0=sum(2*sum((b-j)*rho**j for j in range(1,b))for b in ((N-1-i)//L+1 for i in range(L)))
    r=a0/(N*(N-1))
    summary=dict(N=N,L=L,flip=str(p),pair_visibility=str(v),family_significance='1/100',
                 main_lag=rows[L-1],shuffled_any_rejection_lower=max(lo[m]['shuffled']for m in lo).__str__(),
                 shuffled_any_rejection_upper=str(min(ONE,upper)),
                 shuffled_pair_correlation=str(rat(r)),
                 ordered_mean_CHSH=float(2**.5*(v+v*v*rho)),
                 shuffled_mean_CHSH=float(2**.5*(v+v*v*r)),
                 precision=a.precision)
    a.output.mkdir(exist_ok=True,parents=True)
    name=f'comparison_N{N}_L{L}_v{v.numerator}-{v.denominator}'
    with (a.output/(name+'.csv')).open('w',newline='',encoding='ascii')as f:
        w=csv.DictWriter(f,fieldnames=tuple(rows[L-1]),lineterminator='\n')
        w.writeheader();w.writerows(rows)
    (a.output/(name+'.json')).write_text(json.dumps(summary,indent=2)+'\n',encoding='ascii')
    print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
