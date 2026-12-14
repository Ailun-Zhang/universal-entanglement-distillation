(* Independent exact check of nominal and contaminated output lengths.
   Parameters N=1024, m=N-8, p=1/50, target=99/100.
   All decisions are rational. N[...,k] is used for display only. *)
Module[{n=1024,m=1016,p=1/50,alpha=99/100,eps,pmf,vol,cdf,
        v,q,u,risk,gate,first,table,weights,kraw,vals,rr,ht,
        jl,cm,cp,isep,lambda,pt,den,trial,outer,added,tail,word,
        occ,gp,err,nominal,worst,extra,pad,factor,ord,bracket},
 eps=1/n^2; den=50^m;
 weights=Table[Binomial[m,i],{i,0,m}];
 word=Table[49^(m-i),{i,0,m}];
 pmf=weights word; cdf=Accumulate[pmf]; vol=Accumulate[weights];
 If[Last[cdf]!=den||Last[vol]!=2^m,Abort[]];
 v=(vol[[31]]+(alpha den-cdf[[31]])/word[[32]])/2^m;
 u[x_]:=With[{k=IntegerLength[Numerator[x],2]-IntegerLength[Denominator[x],2]}, k-Boole[x<2^k]];
 first=(Sum[pmf[[i]]vol[[i]],{i,1,32}]+(den-cdf[[32]])vol[[32]])/(den 2^211);
 Print["First match, nominal H at 805: ",N[first,18]];
 gate[gap_,s_,l_]:=Module[{h,c,g,hmax},
  h=Sum[weights[[i]](den-cdf[[i+gap]]),{i,1,32}]/(den 2^s);
  g=cdf[[32]]/den-Sum[pmf[[i]](vol[[i+gap]]-1),{i,1,32}]/(den 2^s);
  hmax=vol[[32]]/2^s;c=(1-l)h+l hmax;
  {m-s,If[l==0,u[1/v],Min[u[1/v],u[1+eps/(l v)]]],g>=alpha,c<=eps,g,c}];
 table=Table[gate[2,217-j,2^-j],{j,0,7}];
 Print["Exact optima at lambda=2^(-j): ",AllTrue[table,#[[1]]==#[[2]] && #[[3]] && #[[4]]&],
       ", ",table[[All,1]],", min G and max H: ",N[{Min[table[[All,5]]],Max[table[[All,6]]]},18]];
 Print["Simple 807, lower/upper,G,H: ",N[gate[1,209,0],18]];
 Print["PPT certificate Dv, spectral slack: ",N[{2^819 v,
    1-2^819 v-4Binomial[m-1,Floor[(m-1)/2]]/2^m},18]];
 Print["Last independent Pauli error q necessary upper at k=799: ",N[1-(1+eps/alpha)^(-1/799),18]];
 (* The recurrence computes the Walsh transform on each shell. *)
 kraw[t_]:=Module[{a=1,b=m-2t,c,total},
   total=1+b;
   Do[c=((m-2t)b-(m-j+1)a)/(j+1); a=b;b=c;total+=c,{j,1,33}];
   {total,total+((m-2t)b-(m-34+1)a)/35}];
 vals=Table[kraw[t],{t,0,m}];
 trial[k_]:=Module[{s,ball,denM,nn,ll,tt,lt,l,vv,k2,k8,rr,zz,ac,nu,xi,lo,hp,hu,mix},
  s=m-k-1;
  {ball,nn,ll,l}=If[k==809,{2,Quotient[weights[[36]],16],Quotient[9weights[[32]],10],0},
                             {1,0,weights[[32]],1/256}];
  denM=vol[[35]]+nn; lt=vol[[31]]+ll;
  vv=vals[[All,ball]];
  k2=Total[weights vv^4]/(2^m denM^3);
  k8=Total[weights vv^16]/(2^m denM^15);
  tt=den-cdf[[35]]-nn word[[36]];
  If[k==809,
    rr=(k2<2^-102&&k8<2^-432&&denM<91 2^s);
    zz=Sum[91^i/(i! 2^51),{i,2,7}]+3^91/2^216,
    rr=(k2<2^-110&&denM<9 2^s);
    zz=3^9/2^55];
  ac=(cdf[[31]]+ll word[[32]])/den;
  nu=Sum[pmf[[i]]vol[[i]],{i,1,32}]/(den 2^s);
  lo=ac-nu-zz; hp=lt tt (1+zz)/(den 2^(s+1));
  hu=lt (1+Ceiling[Sqrt[denM/lt]]zz)/2^(s+1)+lt/2^m;
  mix=(1-l)hp+l hu;
  {k,rr&&lo>=alpha&&mix<=eps&&word[[36]]denM<=tt,N[{lo,hp,mix},16]}];
 Print["Adaptive last check, exact inequalities and {G,H_p,H_mix}: ",trial/@{807,809}];
]