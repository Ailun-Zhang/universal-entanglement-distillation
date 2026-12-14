(* Independent rational check. The two signed probability displacements
   in each row correspond to the first singleton and a subsequent zero.
   The result False is the infeasibility of the forbidden pointwise bound.
   The final True checks the four directed comparison statements. *)
Print[Module[{pp=262144,dd=73728,n=32768,m=31,step,choice,deltas,tab,eta,major,s,g,acc,pr,clean,a,b,lo,hi,pi,d0,d1,drift0,drift1,h,eps,gate,raw0,raw1,z0,z1,ev0,ev1,j,q,l0,l1,h0,h1,k,y,r,v},
 step[w_,j_,y_]:=Module[{t=Total[w],u=w},
    u[[j]]=u[[j]]*(1+y/(dd*((4w[[j]]+t)/(6t))));
    Ceiling[pp*u/t]];
 choice[w_]:=1/6+2w[[2]]/(3Total[w]);
 tab=Table[With[{w=step[{1,1},j,22-2j]},
   {w,step[w,j,0],choice[w]-1/2,choice[step[w,j,0]]-1/2,step[w,j,0]==step[step[w,j,0],j,0]}],{j,1,2}];
 major=Sum[Binomial[9,k]99^(9-k),{k,5,9}]/100^9;eta=2major(1-major);s=1-eta;
 g=(173/200)^16;acc=g*s^7+(1-g)*(2^25-s^7)/(4^16-1);
 clean[j_]:=(g*s^7+(1-g)(2^7*4^(9-j)-s^7)/(4^16-1))/acc;
 pr[j_]:=1-Sum[Binomial[64,k]*acc^k*(1-acc)^(64-k),{k,0,j-1}];
 a=pr[7]*clean[9]^6*clean[6]*s^42;
 b=pr[14]*clean[9]^6*clean[3]^2*s^42;
 lo=18(a+b);hi=lo+126*pr[20]+162eta;
 h=167/10^6;eps=1/n^2;
 pi=2*(527/1000*322/1000+134/100000)*542/1000/pp;
 drift0=(1/4-(4/100)^2)*(579/100/(dd+243)-27/1000/dd)-pi;
 drift1=5793/1000/(4dd)+pi;
 raw0=(1-h^14)*(2/3)*Binomial[m,2]*drift0*(579/100-27/1000);
 raw1=(2/3)*Binomial[m,2]*drift1*5793/1000;
 z0=1-(322/1000+134/100000)/2;z1=1-318/2000;
 d0=318/1000-134/100000;d1=322/1000;
 l0=Min[Abs[tab[[2,3;;4]]]];l1=Max[Abs[tab[[2,3;;4]]]];h1=Max[Abs[tab[[1,3;;4]]]];
 ev0=(1-14h)*Binomial[m,2]/2*(314/1000*d0*l0*(z0-d1*l1)^(m-2)-134/100000*d1*h1*(z1+d1*h1)^(m-2));
 ev1=Binomial[m,2]/2*322/1000*d1*l1*z1^(m-2);
 {tab,Reduce[0<=r<=1&&r(1-r)/(1/6+2r/3)>3/5,r,Reals],
 N[{major,eta,acc,lo,hi,2a-hi/18},26],
 N[{raw0-8960eps,raw1+8960eps,ev0-eps,ev1+eps},30],
 raw0-8960eps>333/10000&&raw1+8960eps<366/10000&&ev0-eps>11/10^6&&ev1+eps<13/10^6}
]];
