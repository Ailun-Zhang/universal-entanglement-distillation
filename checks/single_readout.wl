(* Destructive readout with local flip probability 1/100. Each of the eight
   chains has 47 targets. An adjacent reference is shared. The pilot error
   upper bound is a separate input checked by single.py. *)
Module[{e=2(1/100)(99/100),p=1/50,q=14,m=376,l=48,T,weight,den,base,x,y,
        poly,post,mass,counts,u,H,G,guard,ready,gate,lower,certs},
 weight[a_]:=If[a==0,1-e,e];
 (* Given a reference readout flip a, the sign discrepancy between its
    observed value and the target equals 1 with this probability. *)
 post[a_]:=If[a==0,p,1-p];
 T=Table[12500000 weight[b] ((1-post[a])(1-post[b])+
             (post[a](1-post[b])+post[b](1-post[a]))x+post[a]post[b]x^l),
         {a,0,1},{b,0,1}];
 den=5000^8*12500000^m;
 base=2^IntegerLength[den,2];
 (* No carrying can occur. The coefficient of x^i is the weight of i
    lost slots, counting a rejection as 1 and a wrong target as 48. *)
 poly=Nest[Expand[#.T]&, {4901,99},47]//Total;
 mass=PowerMod[poly/.x->base,8,base^(m+1)];
 counts=Reverse[IntegerDigits[mass,base,m+1]];
 ready=Table[Sum[If[Floor[(m-i)/l]==k,counts[[i+1]],0],{i,0,m}]/den,{k,1,7}];
 H=8(1+2q)/(4^q-1);
 gate=Ceiling[3 q(l-2q)/(2(1-4^-q))+q^2+q];
 guard=45053/10000000;
 u[f_]:=((1-e)^(2q)+2q e (1-e)^(2q-1))(1-f)^(2gate);
 G[j_,f_]:=(1-guard)Sum[ready[[k]] Sum[Binomial[k,i]u[f]^i(1-u[f])^(k-i),{i,j,k}],{k,j,7}]-H;
 certs={G[3,0],G[2,1/10000]};
 {((poly/.x->1)^8==den),gate,H<1/1024^2,And@@(#>99/100&/@certs),
     N[{H,Total[ready],u[0],u[1/10000],certs},18]}
]
