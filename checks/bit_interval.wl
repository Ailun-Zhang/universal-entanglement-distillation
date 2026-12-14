(* Endpoints for the whole interval, 12% through 13.6% one-sided X.
   Only the lower bound on pilot success and upper on fixed schedules
   extend as a pair. No claim of uniform sharpness on this interval. *)
Module[{n=32768,e,eps,d,eval,low,high,r,p,u,a,v,tail,h},
  tail[m_,t_,x_]:=Sum[Binomial[m,j] x^j (1-x)^(m-j),{j,t,m}];
  e=2n tail[9,5,1/100];eps=n^-2;
  h= (2^25-1)/(2^32-1);
  eval[p_]:=Module[{z=(1-p)^16,s,b,m,q,d0},
    s=z+(1-z)h;
    b=Floor[2^112 tail[64,7,s](z/s)^7]/2^112;
    m=18 Sum[tail[64,Ceiling[60j/9],s],{j,1,9}];
    q=tail[31,4,b]-e-eps;
    d0=262((1-p)^60+1/(4^20-1))+e;
    {p,d0,m,q,d0+3m/72}];
  low=eval[3/25];high=eval[17/125];
  {N[{low,high},14],low[[5]]<748/1000,low[[2]]<124/1000,high[[4]]>9928/10000,
  FullSimplify[D[u/(h+(1-h)u),u]>0,Assumptions->0<u<1]}]
