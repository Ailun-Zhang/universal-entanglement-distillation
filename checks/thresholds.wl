(* Upper bounds on reported counts after the same first receiver.
 Each arm must be chosen before inspecting the new frame. Reads are
 coupled to ideal reads, and the error probability is charged once. *)
Module[{x=173/200,n=32768,tail,u,a,t7,t14,lo,hi,slip,f,p73,p19,save,
  w0=131072,w1=131136,w2=131041,w3=131104,prob,test},
 tail[m_,j_,p_]:=Sum[Binomial[m,i]p^i(1-p)^(m-i),{i,j,m}];
 u=x^16;a=u+(1-u)(2^25-1)/(2^32-1);
 t7=tail[64,7,a]; t14=tail[64,14,a];
 lo=t7(u/a)^7-t14;
 hi=t7((u+2^-19)/a)^7+1/(4^21-1)+t14;
 slip=2n tail[9,5,1/100]; f=x^60+1/(4^20-1);
 p73=1-(1-14f) Sum[Binomial[31,i](3189/10000)^i(675/1000)^(31-i),{i,0,4}]+slip;
 prob[a_,b_]:=1/6+2/3 b/(a+b);
 p19=1-(1-14f) (31/2)(312/1000)(1-501/1000 (325/1000+8 f))^30+slip;
 test={lo>312/1000,hi<325/1000,t14<61/10000,8f<61/10000,
 p73<99/100,p19<98/100,Max[prob[w0,w1],prob[w2,w3]]<501/1000,
 Ceiling[2^18 {w0,w1}/(w0+w1)]=={w2,w3},Ceiling[2^18 {w2,w3}/(w2+w3)]=={w2,w3}};
 {test,N[{lo,hi,t14,8f,p73,p19,prob[w0,w1],prob[w2,w3]},15]}]
