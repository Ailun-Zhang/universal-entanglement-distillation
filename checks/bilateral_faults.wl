(* Unencoded physical outputs after local two-wire depolarizing faults.
   R is the completely depolarizing map on the selected d-dimensional side.
   Verify the rank-one operator gap on a basis and scalar implications. *)
Module[{f,a,lam1,lam2,charge,gn,n=1024,eps=2^-20,limit,ff,g,k,cap,aux,grp,
        d,i,j,one,gap,check,s,t,D0,vec,X,coords,tr,M,u,v,principal},
 a=3f/(15-16f);
 lam1=(15-16f)/(15-12f);lam2=(15-16f)/15;
 charge[x_,d_]:=(1-x)/x(1-d^-2);
 grp=FullSimplify[{charge[lam1,2]==a,charge[lam2,4]==5 a,
              charge[lam2,4]>=2 a},Assumptions->0<f<15/16];
 check[s_]:=Module[{z=Length[s],P,w,b,c,r},
  P=DiagonalMatrix[s];w=Flatten[DiagonalMatrix[Sqrt[s]]]/Sqrt[z];
  b=Outer[Times,w,w];c=KroneckerProduct[P,IdentityMatrix[z]];
  r=KroneckerProduct[IdentityMatrix[z],Total[s] IdentityMatrix[z]-P/z]/z;
  And[FullSimplify[r-b+c/z^2==
    (z Total[s] IdentityMatrix[z^2]+c-KroneckerProduct[IdentityMatrix[z],P]-z^2 b)/z^2],
    FullSimplify[Min[Eigenvalues[r-b+c/z^2]]>=0]]];
 principal=check/@{{0,1},{2,2},{7/12,13/7},{1,1,1,1},{1,3,7,19},{0,1,0,3}};
 (* The factors for matched and mismatched basis vectors in the SVD proof.
    Test the uniform filter reduction and its off-diagonal positivity. *)
 aux=FullSimplify[{d t+u-v>=0, t/d<=d t/d^2},
          Assumptions->d>=2&&t>=0&&u>=0&&0<=v<=t];
 (* m=number of noisy laboratories. Exact rearranged upper bounds. *)
 cap[k_,m_]:=(eps(15-16f+3m f k)/(3m f)+5 n eps/3)/k;
 limit[k_,m_,g_]:=15 eps/(3m(k g-5n eps/3)+eps(16-3m k));
 ff=1/10000;
 {grp,principal,aux, Table[N[{cap[1,j]/.f->ff,cap[160,j]/.f->ff,
    limit[160,j,99/100],3j ff(160*99/100-5n eps/3)/(15-16ff+3j ff 160)},18],{j,1,2}],
    (cap[1,2]/.f->ff)<26/1000,limit[160,2,99/100]<15052/10^12}
]
