(* CSS Golay two-level verification by a fresh Walsh calculation.
   The 23-bit binary error is mapped to eleven checks and one parity.
   All comparisons precede numerical display. *)
Module[{f=1/10000,n=1024,eps=1/2^20,row,basis,words,wts,mask,masses,
        soft,poll,tau,cap,ratio,upper,fee,aux,calc,rows,odds,claims},
 row=BitXor[16^^ae3,2*16^^ae3]; mask=2^23-1;
 basis=Append[Table[row*2^i,{i,0,10}],mask];
 words=Fold[Function[{old,t},Join[old,(BitXor[t,#]&)/@old]],{0},basis];
 wts=DigitCount[#,2,1]&/@words;
 Print["Parity-check rank 12: ",Length[Union[words]]==4096];
 Print["Odd enumerator: ",InputForm[Counts[Take[wts,-2048]]]];
 Print["Maximal anticommuting fraction: ",8/15];
 poll=Sum[Binomial[9,i]99^(9-i),{i,5,9}]/100^9;
 upper[x_,k_]:=Ceiling[2^k*x]/2^k;
 soft[x_]:=Module[{c=Ceiling[x 2^52],den=2^52,h,hh,b,z,prob,pairs},
   h=Table[(den-2c)^i den^(23-i),{i,0,23}][[wts+1]];
   Do[
     hh=Partition[h,2^i];
     h=Flatten[(With[{a=Take[#,2^(i-1)],b=Take[#,-2^(i-1)]},Join[a+b,a-b]]&)/@hh],
     {i,1,12}];
   If[Min[h]<0 || Total[h]!=4096den^23,Abort[]];
   pairs=Tally[Transpose[Partition[h,2048]]];
   z=upper[2 Total[(#[[2]]*(1+Floor[Sqrt[2^184 (Times@@#[[1]])]]))&/@pairs]/
             (2^92*4096den^23),76];
   prob=(253z^7+1288z^11+506z^15+z^23)/2;
   {z,prob}
 ];
 aux=soft[poll][[2]];
 calc[c_,j_,g_]:=Module[{t,v,r,penalty,ideal},
   t=(1-(1-16f/15)^g (1-2poll))/2;
   {v,r}=soft[t];
   penalty=4j(c-1)r+2n aux;
   ideal=j(4^(c-13)-1)/(4^(c-1)-1);
   {c,g,ideal+penalty<eps,N[{t,v,r,penalty,ideal+penalty},18]}];
 rows=calc@@@{{20,16,333},{22,15,396},{32,13,500}};
 Print["{C,G,passes,{theta,Z,binary bound,penalty,total}}: ",InputForm[rows]];
 Print["All pass: ",And@@rows[[All,3]]]
]