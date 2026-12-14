(* Independent packet polynomial certificate. Requires deadline_errors.csv.
   All inequalities and coefficient contractions use exact integers.
   The final decimal display alone uses numerical approximation.
   The pilot has an independent reverse-time check in reverse_margin.py. *)
Module[{root=DirectoryName[$InputFileName],rows,U,P,J,cap,groups,
 n=1024,dmax=12,q=12,vol,open,close,score,gate,charge,check,flag,
 pilot,y,summary,ans,ratios,readout,expect,zz,v,w,ii,gg,wedge},
 rows=Map[FromDigits,StringSplit[#,","]]&/@Rest[Import[FileNameJoin[{root,"deadline_errors.csv"}],"Lines"]];
 If[Length[rows]!=396||!And@@(Last[#]==2^58&/@rows),Abort[]];
 readout=2n Sum[Binomial[9,i]99^(9-i),{i,5,9}]/100^9;
 J[c_]:=Min[16,Floor[(n-dmax^2)/(c-1+3dmax)]];
 U[m_,l_]:=Max[l,Ceiling[m/3]];
 P[c_,l_]:=c-1+q+U[c-1,l]+U[q,l];
 groups[m_,l_]:=Module[{g=U[m,l],a,b},
   Flatten[Table[
    a=Quotient[m+g+l-i,l];
    b=Quotient[g+l-i,l];
    Join[ConstantArray[Ceiling[a/b],Mod[a,b]],
         ConstantArray[Floor[a/b],b-Mod[a,b]]],{i,l}]]];
 (* Balanced binary decision tree with e leaves has two successive depths. *)
 open[m_,l_]:=CoefficientList[Expand[Times@@Map[
    Function[e,If[e==1,50,With[{t=IntegerLength[e-1,2]},
         49^e zz^(e-1)+49^(e-1)((2e-2^t)zz^(e-1-t)+(2^t-e)zz^(e-t))]]],
    groups[m,l]]],zz];
 (* Enumerate all endpoint parities; cap by log2 of list size. *)
 close[l_]:=close[l]=Module[{edges=groups[q,l],terms},
   terms=Map[Function[subset,With[{ww=Times@@edges[[subset]]},
       If[ww==1,0,IntegerLength[ww-1,2]] -> ww 49^(Total[edges]-Length[subset])]],
      Subsets[Range[Length[edges]]]];
   Merge[terms,Total]];
 gate[m_,r_]:=q+Ceiling[3/4 (q(2m-q-1)+r(2(m-q)-r-1)/2)];
 charge[g_,False]=2^64;
 charge[g_,True]:=charge[g,True]=Floor[2^64(9999/10000)^(2g)];
 check[c_,l_,flag_]:=Module[
   {o=open[c-1,l],cl=close[l],parts,den,out,tails,pi,target,total,y},
   parts=Sum[Sum[If[m-q-r>0,zz^(m-q-r)o[[m+1]]cl[r]charge[gate[m,r],flag],0],
                  {r,Keys[cl]}],{m,0,c-1}];
   den=2^64 50^P[c,l];
   parts=Expand[parts+den-(parts/.zz->1)];
   out=CoefficientList[Expand[parts^J[c]],zz];
   If[Total[out]!=den^J[c]||Min[out]<0,Abort[]];
   pi=Total[Cases[rows,{c,l,_,_,v_,w_}:>v/w]];
   tails=Reverse[Accumulate[Reverse[out]]];
   total=den^J[c];
   target=Select[Range[1,Length[out]-1],
      (1-pi)tails[[#+1]]-total(readout+J[c]/4^q+99/100)>=0&];
   If[Length[target]==0,Abort[]];
   {Max[target],tails,total,pi}];
 expect={{63,57},{82,73},{169,134}};
 summary=Table[
   ans=Table[check[c,l,flag],{l,dmax}];
   y=Min[ans[[All,1]]];
   {c,flag,y,N[Min[((1-#[[4]])#[[2,y+1]]/#[[3]]-readout-J[c]/4^q)&/@ans],16]},
   {c,{20,22,32}},{flag,{False,True}}];
 Print["(C,flag,uniform threshold,worst joint success lower): ",InputForm[summary]];
 Print["Agreement with 80-bit Python: ",summary[[All,All,3]]==expect];
]