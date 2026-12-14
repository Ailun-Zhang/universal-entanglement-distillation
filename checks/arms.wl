(* Exact rational certificates for the two-arm comparison at N=32768.
   Independent bit labels with probability 27/200 per pair, or delayed
   phase flips at lag 8 with probability 1/50. Local one-read error 1/100. *)
Module[{n=32768,t=27/200,e,eps,u,c,a,l,delta,b,lowerG,lowerP,upperF,
 phase,phaseFlat,meanBound,blind,blind72,r,k,u0,tail,checks,delay},
 eps=1/n^2;
 tail[m_,j_,p_]:=Sum[Binomial[m,i] p^i(1-p)^(m-i),{i,j,m}];
 e=tail[9,5,1/100];delta=2n e;
 u=(1-t)^16; c=(2^25-1)/(2^32-1);
 a=u+(1-u)c; l=tail[64,7,a]; b=l(u/a)^7;
 (* A dyadic floor before later powers is conservative and faster. *)
 b=Floor[2^100 b]/2^100;
 upperF=262((1-t)^60+1/(4^20-1))+delta;
 lowerG=1-(1-b/2)^31-delta-eps;
 lowerP=tail[31,4,b]-delta-eps;
 phaseFlat=2^-7(49/50)^168;
 meanBound=18*9*64/60*(2^-8(49/50)^8+1/128);
 r=(140+160*31-4680(99/100-phaseFlat-delta))/(160-meanBound);
 blind=upperF+1-(1-l)^3;
 blind72=upperF+3*18/72*Sum[tail[64,Ceiling[60i/9],a],{i,1,9}];
 checks={upperF<444/10000,lowerG>9945/10000,lowerP>995/1000,r<3,blind<932/1000,blind72<44/100};
 {checks,N[{u,c,a,l,b,delta,upperF,lowerG,lowerP,phaseFlat,meanBound,r,blind,blind72},17]}]
