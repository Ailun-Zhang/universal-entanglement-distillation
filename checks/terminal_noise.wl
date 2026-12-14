(* Independent algebra for local terminal channels and joint release.
   Each local two-qubit gate is followed by a uniform nonidentity Pauli
   with probability f. Ancillas start in product, only one-qubit
   instruments and the indicated two-qubit gates are available locally. *)
Module[{f,c,r,p,d,t,u,v,a,b,g,eps,n,k,scope,peak,coef,schur,examples,concs},
 c=(1-f)/(1-4 f/5); r=f/(5-4 f);
 p=(1-r)^2+r^2/3;
 scope=0<=f<=5/6;
 (* The one-leg depolarizing parameter actually reaches 1/3 at 5/6.
    For the two-leg channel compare its eigenvalue with c^2. *)
 peak=FullSimplify[{c==1-r,c>=1/2,1-f<=c^2,1/4<=c^2,
   (1-f)^2+f^2/15<=p^2,(1-c)/c==f/(5(1-f)),1-p>=2 f/5},Assumptions->scope];
 coef=Table[
  a=t+(1-t)/d^2; b=a t-(1-t)/d^2;
  FullSimplify[{a>=1/d,b>=0, a (1-t)+b==t,
     D[u/(a(1-t)+b u),{u,2}]<=0,
     a(t u+1-t)>=(1-t)v/d^2},
     Assumptions->(1/(d+1)<=t<1 && 0<u<=d && 0<=v<=d)],{d,{2,4}}];
 (* SVD of a normalized filter. Diagonal block of the desired PSD gap. *)
 schur[d_,t_,g_]:=Module[{z=Max[1/d,t+(1-t)/d^2],A,vec},
    vec=Sqrt[g]; A=DiagonalMatrix[z(t g+1-t)-(1-t)g/d^2]-
                   (t/d) Outer[Times,vec,vec];
    And@@Table[FullSimplify[Det[A[[s,s]]]>=0],{s,Rest@Subsets[Range[d]]}]];
 examples=Table[schur[Length[g],t,g],{g,{{1,1},{1/3,5/3},{2,0},
       {3,1,0,0},{1/4,1/2,1,9/4},{4,0,0,0}}},{t,{0,1/5,1/3,1/2,9/10,9999/10000,1}}];
 n=1024;eps=1/n^2;k=160;
 concs={4 n eps+5(1-f)eps/f,5 eps/(k 99/100-4 n eps+5 eps),
       5eps/(2 k 99/100),99/100(p^(-k)-1),eps/(p^(-k)-1)};
 (* Compare all principal minors exactly, including zero. *)
 {peak,coef,And@@Flatten[examples],N[concs/.f->1/10000,18],
   (4 n eps+5(1-f)eps/f/.f->1/10000)<52/1000}
]
