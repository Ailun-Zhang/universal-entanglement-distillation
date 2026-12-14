(* Independent convolution at representative horizons with the filter
   selected after the original first frame. The pilot failure upper input 0.006830002 includes the two
   constant sign words. Gate and acceptance laws are recomputed here. *)
Module[{p=1/50,d=8,vote,z,pilot=6830002/10^9,
        trial,poly,dist,per,a,shield,gates,qsize,record,points,ans,bin},
 vote=Sum[Binomial[9,i] (1/100)^i (99/100)^(9-i),{i,5,9}];
 a=(1-p)^2+p^2;
 bin[n_,k_,v_]:=Binomial[n,k]v^k(1-v)^(n-k);
 qsize[cap_,m_,n_]:=Max[2,Ceiling[IntegerLength[m cap n^2,2]/2]];
 (* Independent grouped binomial interval probabilities by beta CDF. *)
 trial[m_,u_,l_,q_,f_]:=Module[{nt,cen,pass,tail,z0},
   nt=8 Quotient[u-8,16];
   cen=Ceiling[3 q(l-2q)/(2(1-4^-q))+q^2+q];
   pass=N[((1-p)^2/a)^l(1-f)^(2cen),65];
   tail[t_]:=Which[t<=0,1,t>nt,0,True,BetaRegularized[N[a,70],t,nt+1-t]];
   z0=Table[tail[j l]-tail[(j+1)l],{j,0,Quotient[nt,l]}];
   Table[Sum[z0[[1+j]]bin[j,k,pass],{j,k,Length[z0]-1}],{k,0,Length[z0]-1}]];
 record[{n_,f_,r_}]:=Module[{h,l,b,m,q,T,j,A,u,cut,k,first,later,c,t,final,P,pf},
 h=IntegerLength[n-1,2]; l=Max[56,h Ceiling[Sqrt[h]],4Ceiling[Sqrt[h]]];
 b=Min[n,Max[1024,h l]];m=Quotient[n,b];T=Quotient[b-176,l];
 q=qsize[T,m,n];j=2Floor[h^(1/4)];u=Max[2,Ceiling[Sqrt[m]]];
 A=j^2 Ceiling[m^(1/4)];P=(m j)^3;
 k=r/(l-2q);
 first=trial[m,b-176,l,q,f];
 later=trial[m,b,l,q,f];
 cut=1;
 later*=cut;later[[1]]+=1-cut;
 final=Nest[ListConvolve[later,#,{1,-1},0]&,first,m-1];
 pf=(1-pilot)Total[Drop[final,k]]-2 n vote-1/n^2;
 {n,m,l,q,r,f,Abs[Total[final]-1]<10^-35,N[pf,16],pf>99/100 && pf-(1-pilot)final[[k+1]]<99/100}];
 points={{32768,0,4680},{32768,1/10000,3580},{100000,0,20582},{100000,1/10000,13202}};
 ans=record/@points;
 {ans,And@@Flatten[ans[[All,{7,9}]]]}
]
