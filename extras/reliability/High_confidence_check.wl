(* Independent high-confidence proof check via shell recurrence.
   Exact arithmetic except decimal display.  N=1024, ell=8, alpha=1-N^-2. *)
Module[{m=1016,n=1024,eps=2^-20,alpha=1-2^-20,base=2^261,lim=3*2^259,
        bins=2^257,counts,word,vol,pmf,cdf,q,prob,den=50^1016,
        rank,v,ws,kraw,sp,cap,moments,zz,low,last,gt,tail,vals,lf,
        hUpper,hrisk,beta,k,d,gap,wordvol},
 counts=Table[Binomial[m,i],{i,0,m}];
 vol=Accumulate[counts]; word=Table[49^(m-i),{i,0,m}];
 pmf=counts word; cdf=Accumulate[pmf];
 rank=vol[[45]]+(alpha den-cdf[[45]])/word[[46]];
 v=rank/2^m;
 lf[z_]:=With[{b=IntegerLength[Numerator[z],2]-IntegerLength[Denominator[z],2]},b-Boole[z<2^b]];
 kraw[t_]:=Module[{u=1,w=m-2t,tot=1+m-2t,z},
   Do[z=((m-2t)w-(m-i+1)u)/(i+1);u=w;w=z;tot+=z,{i,1,44}];
   {tot,3tot+2((m-2t)w-(m-45+1)u)/46}];
 sp=kraw/@Range[0,m]; ws=sp[[All,2]];
 cap=ws[[1]]/(3bins);
 moments=Map[Function[row,With[{r=row[[1]],b=row[[2]]},
        Total[counts Abs[ws]^r]/(3*2^m ws[[1]]^(r-1))<2^-b]],
        {{3,70},{4,130},{10,379},{32,689}}];
 zz=415^2/(6*2^70)+Sum[415^(r-1)/(r! 2^130),{r,4,9}]
    +Sum[415^(r-1)/(r! 2^379),{r,10,31}]+3^415/(415*2^689);
 low=Sum[pmf[[i]] vol[[i]] bins/(15bins-vol[[i]])^2,{i,1,45}]/den;
 last=word[[46]]lim/(12den);
 gt=(cdf[[45]]+(lim-vol[[45]])word[[46]])/den-low-last-zz;
 tail=1-(cdf[[46]]+2pmf[[47]]/3)/den;
 vals=Table[k=735+j; d=m-k-4;
    hUpper=lim/2^(d+4)+zz;
    hrisk=(1-2^-j)tail hUpper+2^-j(hUpper+lim/2^m);
    {k,Min[lf[1/v],lf[1+eps 2^j/v]],hrisk},{j,0,20}];
 Print["Moments and occupancy test: ",moments,", ",cap<415,", ",N[cap,16]];
 Print["Naked endpoint fourth moment on A: ",
   Total[counts sp[[All,1]]^4]<2^(m-124)lim^3];
 Print["Oracle upper at high confidence, log rank: ",
          {lf[1/v],N[Log[2,rank],17]}];
 Print["Success vs alpha, min risk slack: ",N[{gt,alpha,eps-Max[vals[[All,3]]]},18]];
 Print["All exact high-confidence assertions: ",
    gt>alpha&&zz<10^-11&&AllTrue[vals,#[[1]]==#[[2]]&&#[[3]]<eps&]
       &&cdf[[45]]<alpha den<cdf[[46]]&&vol[[45]]<lim<vol[[46]]];
]