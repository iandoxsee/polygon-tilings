\\ Supplemental arithmetic check. Run gp -s 256M -fq last_four.gp.
ck(b)=if(!b,error("check failed"));
check(n)={
  my(T);
  \\ Use the real trace polynomial, since polsubcyclo need not choose our generator.
  my(Y=Mod(y,polcyclo(n,y)));
  T=subst(minpoly(Y+1/Y),variable(minpoly(Y+1/Y)),x);
  my(K=nfinit(T),d=poldegree(T),z=Mod(x,T));
  my(P=vector(3,i,idealprimedec(K,[2,3,5][i])));
  for(i=1,3,ck(#P[i]==1);P[i]=P[i][1]);
  ck(P[1].f==d);
  print(n," (e,f) at 2,3,5 ",vector(3,i,[P[i].e,P[i].f]));
  my(v=vector(8));
  v[1]=2;v[2]=z;
  for(i=3,8,v[i]=z*v[i-1]-v[i-2]);
  my(a=v[2],b=v[3],k=v[5],f=v[8],r=(a-b)*(f-k),t=(a-k)*(f-b));
  my(M=matrix(2,3,i,j,idealval(K,[r,t,r-t][j],P[i+1])));
  print("  v(r,t,r-t), no twist ",M);
  ck(M==if(n==45,[0,2,0;0,1,0],[0,0,0;2,2,2]));
  for(i=1,3,ck(abs(norm([r,t,r-t][i]))==3^(M[1,i]*P[2].f)*5^(M[2,i]*P[3].f)));
  if(n==45,ck(abs(norm(v[3]-v[4]))==3^2);ck(abs(norm(v[5]-v[6]))==5^3));
  print("  F(-2), F(-1), F(0), F(1), F(2) ",vector(5,i,subst(T,x,i-3)));
}
check(45)
check(75)
