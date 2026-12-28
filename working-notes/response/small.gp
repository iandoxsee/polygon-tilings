\\ Exclude relations among the seven residual positions using traces.
default(parisize,128000000);
check(ok,label)=if(!ok,error(label));
joinpol(F,a)=polresultant(subst(F,x,y),x^2-y*a*x+y^2+a^2-4,y);
verify()={
 my(w0=Mod(w,w^4-10*w^2+1),s=(11*w0-w0^3)/2,t=(w0^3-9*w0)/2,
    C=[2+s,2+t,3,2,1,2-t,2-s],count=vector(7),deg=vector(7),ids,F,a,H,G,r,U);
 check(s^2==3 && t^2==2,"field");
 for(mask=1,127,
   ids=select(i->bittest(mask,i-1),[1..7]);
   F=x-2-z*C[ids[1]];
   for(i=2,#ids-1,F=joinpol(F,2+z*C[ids[i]]));
   a=if(#ids==1,2,2+z*C[ids[#ids]]);
   H=lift(subst(F,x,a));
   G=0;for(i=0,3,G=gcd(G,polcoef(H,i,w)));
   check(G!=0,"identically zero");
   r=nfroots(,G);
   check(!sum(i=1,#r,r[i]>0 && issquare(r[i])),"rational collision candidate");
   if(sum(i=1,#r,r[i]>0),print("positive rational candidate ",ids," ",r));
   count[#ids]++;deg[#ids]=max(deg[#ids],poldegree(G,z)));
 print("counts ",count," max rational gcd degrees ",deg)
}
verify()
slopes()={
 my(w0=Mod(w,w^4-10*w^2+1),s=(11*w0-w0^3)/2,t=(w0^3-9*w0)/2,
    C=[2+s,2+t,3,2,1,2-t,2-s],ids,F,a,H,G,r,U);
 for(j=1,2,
   ids=if(j==1,[2,4,6],[1,3,4,5,7]);
   U=vector(7,i,z*C[i]*prod(h=1,#ids,if(ids[h]==i,1,4+z*C[ids[h]])));F=x-U[ids[1]];
   for(i=2,#ids-1,a=U[ids[i]];F=polresultant(subst(F,x,y),(x-y-a)^2-4*y*a,y));
   a=U[ids[#ids]];
   H=lift(numerator(subst(F,x,a)));
   G=0;for(i=0,3,G=gcd(G,polcoef(H,i,w)));
   check(G!=0,"identically zero");
   r=nfroots(,G);
   check(!sum(i=1,#r,r[i]>0),"positive rational slope candidate");
   print("slopes ",ids," ",poldegree(G,z)," ",r))
}
slopes()
special()={
 my(p=1000009,z,g,u,v=[9,18,27,4,20,28],t,B=List([1]));
 while(!isprime(p),p+=72);
 z=znprimroot(p)^((p-1)/72);
 check(znorder(z)==72,"72nd root");
 g=ffgen(p^2,'g);B=List([1+0*g]);
 for(i=1,#v,
    t=2+16*(2+z^v[i]+z^(-v[i]))+0*g;
    u=(t+sqrt(t^2-4))/2;
    check(u+1/u==t,"trace");
    for(j=1,#B,listput(B,B[j]*u)));
 check(#Set(Vec(B))==64,"weight four collision");
 print("weight four: ",#B," distinct subset products modulo ",p)
}
special()
print("All residual checks passed.")
