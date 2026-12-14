(* Run independently of the Python tables. Only exact rational comparisons. *)
Module[{lag = 8, a = 1/50, b = 1/5, alpha = 99/100, c = 23/25, memo,
        point, cert, l2, law, rankTest, tables, rows, tel, y, n, test, h, p},
 l2[x_] := IntegerLength[Floor[x], 2]-1;
 (* At the stopping shell fractional likelihood rank is computed by exact
    division, including the fraction of this shell needed for the target. *)
 point[m_,p_,t_] := Module[{A=Numerator[p],B=Denominator[p],w=0,v,weight,x=0},
   v=t B^m;
   weight=(B-A)^m;
   While[weight Binomial[m,w]<v,
    x+=Binomial[m,w];
    v-=weight Binomial[m,w];
    w++; weight=Quotient[weight A,B-A]];
   {w, x+v/weight}];
 law[m_,p_,k_] := Binomial[m,k] p^k (1-p)^(m-k);
 cert[n_] := Module[{m=n-lag,eps=1/n^2,tau,w,sa,sb,st,scale,
       lower,upper,v0,v1,k0,k1,cok,d,h,ps,ws,ratio,lo,hi},
  tau=alpha/(1-eps);
  {w,sa}=point[m,a,tau]; sb=Last@point[m,b,tau]; st=Last@point[m,a,alpha];
  scale=eps 2^m;
  If[n<=1024,
   ps=Subdivide[a,b,128]; ws=First[point[m,#,tau]]&/@ps;
   cok=And@@Table[
      lo=ws[[i]];hi=ws[[i+1]];
      h=Min[Outer[law[m,#1,#2]&,ps[[i;;i+1]],{lo,hi}]];
      (1-c)h lo >= (tau-alpha)(m-lo+1), {i,128}],
   d=Ceiling[Sqrt[1+12m b(1-b)]];
   cok=(1-c) (1-tau)w >= d(tau-alpha)(m-w+1)];
  v0=l2[scale/sb]+Boole[scale/sb != 2^l2[scale/sb]];
  v1=l2[scale/sa]; k0=l2[scale/sb]; k1=l2[1+scale/st];
  lower=IntegerLength[Ceiling[c (v1-v0+1)/2]-1,2];
  upper=IntegerLength[Ceiling[(k1-k0+2)/(2c(1-2^(-k0)))]-1,2];
  {n, v0,v1,k0,k1,lower,upper,
    l2[2scale/((n+1)lag(lag+1)sa)],k1,
    And[cok,lower==upper,lower<=v0,k1==v1]}];
 rows=cert/@(2^Range[8,14]);
 tel=FullSimplify[Sum[2^(r-1),{r,1,y}]==2^y-1,
           Assumptions->Element[y,Integers] && y>0];
 test=And[tel,And@@rows[[All,-1]],rows[[3,6;;9]]=={9,9,784,799}];
 <|"N,v0,v1,k0,k1,gLow,gHigh,ranked,known,ok"->rows,
   "tail budget"->tel,"all"->test|>
]
