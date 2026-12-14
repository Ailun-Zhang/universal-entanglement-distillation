(* Direct checks of the new finite-length formulas and the Bell witness.
   Use Get["checks/experiment.wl"]. This does not read the CSV files. *)
Module[{n=1024,d=8,p=1/50,v=19/20,xa,xb,ya,yb,basis,phi,x,y,z,id,kron,
 h,cp,gate,operator,pull,pauli,sign,axis,trace,S,prob,hits,roles,rolesQ,edges,
 wins,cut,local,det,eta,L=56,q=12,f=1/10000,g,nu,M=416,G,C,bin,
 clean,loss,nominal,gateSafe,full,bounds,W,alpha,tf,bb,den,cost,rank,
 raw,marginal,eps=1/1024^2,rates,result,inc,conj,axisA,axisB},
 {id,x,y,z}=PauliMatrix/@Range[0,3];
 kron=KroneckerProduct;
 h={{1,1},{1,-1}}/Sqrt[2];
 cp[a_]:=ArrayFlatten[{{id,0id},{0id,a}}];
 pull=And@@Flatten[Table[ConjugateTranspose[cp[u]].kron[t,id].cp[u]==kron[t,u],
     {u,{id,x,y,z}},{t,{x,y}}]];
 phi[t_]:={1,0,0,(-1)^t}/Sqrt[2];
 (* Reference pair measured in X. The score at u=1 uses its parity. *)
 axisA[i_]:=If[i==0,z,x];
 axisB[i_]:=(z+(-1)^i x)/Sqrt[2];
 sign=Table[Sum[(-1)^(i j+i a) phi[b].kron[axisA[i],axisB[j]].phi[b],
              {i,0,1},{j,0,1}],{a,0,1},{b,0,1}];
 S=FullSimplify[Sqrt[2]v(1+v(1-2p))];
 prob=1/2+S/8;
 roles={0,1,2,4,5,8,10};
 rolesQ[t_]:=MemberQ[roles,Mod[t,15]];
 edges=Table[Count[Table[rolesQ[i]&&!rolesQ[i+j],{i,0,4095-j}],True],{j,1,14}];
 bin[m_,k_,b_]:=Binomial[m,k] b^k (1-b)^(m-k);
 local[m_,k_]:=Sum[bin[m,j,3/4],{j,k,m}];
 wins=Table[First@Select[Range[860,869],14 local[m,#]<=1/100&],
            {m,Min[edges],Max[edges]}];
 det=Table[Sum[bin[m,k,N[prob,65]],{k,wins[[1+m-Min[edges]]],m}],
            {m,Min[edges],Max[edges]}];
 (* Compute mixture over numbers of complete consecutive accepted packets. *)
 nu=p^2+(1-p)^2;
 clean=((1-p)^2/nu)^L;
 loss=2n Sum[bin[9,j,1/100],{j,5,9}];
 C=Table[Total[Table[bin[M,j,nu],{j,L i,Min[M,L(i+1)-1]}]],{i,0,Floor[M/L]}];
 g=Ceiling[q^2+q+3q (L-2q)/(2(1-4^(-q)))];
 G[j_,f0_]:=Sum[C[[i+1]]Sum[bin[i,k,clean(1-f0)^(2g)],{k,j,i}],
                  {i,j,Floor[M/L]}];
 (* An independent upward rational bound on the pilot loss. *)
 nominal=(1-6568/10^6)G[5,0]-loss-7/(4^q-1);
 gateSafe=(1-6568/10^6)G[3,f]-loss-7/(4^q-1);
 (* Intrinsic lower bound on undetected output noise. *)
 bounds=Table[1-(1+eps/(99/100))^(-1/k),{k,{160,650}}];
 (* Resource upper limit on phase order erased. Restricted to one-pair success. *)
 W=128;
 bb={{49,1},{1,49}};
 full={{1,0},{0,1}};
 
 raw={ {1,0},{0,1} };
 Do[raw={Append[49raw[[1]]+raw[[2]],0],Prepend[raw[[1]]+49raw[[2]],0]},{W-1}];
 marginal=Total[raw];
 Do[marginal=ListConvolve[marginal,marginal,{1,-1},0],{3}];
 den=Total[marginal];tf=Binomial[n,#]&/@Range[0,n];
 rank=Reverse@Ordering[marginal/tf];
 cost[frac_]:=Module[{remaining=frac 2^n,total=0,take},
   Do[take=Min[remaining,tf[[j]]];
      total+=marginal[[j]]take/tf[[j]];
      remaining-=take;If[remaining==0,Break[]],{j,rank}];total/den];
 rates=cost/@{eps,1/2};
 result=And[pull,sign==2 Sqrt[2]IdentityMatrix[2],Total[C]==1,
    Length[marginal]==n+1,den==(2 50^(W-1))^d,marginal==Reverse[marginal],
    44272255/10^8<rates[[1]]<44272256/10^8,
    91593704/10^8<rates[[2]]<91593705/10^8,
    edges[[8]]==1091,Min[det]>.993,nominal>99/100,gateSafe>99/100,g==733];
 <|"all"->result,"Pauli pullback"->pull,"CHSH ideal signs"->sign,
   "CHSH at v=.95"->N[S,16],"trials"->edges,"critical by size"->wins,
   "least power"->N[Min[det],12],"pilot charge"->N[6568/10^6,12],
   "packet verification"->N[{nominal,gateSafe},14],"mean gates upper per node"->g,
   "silent final faults upper"->N[bounds,12],"order erased caps"->N[rates,16]|>
]
