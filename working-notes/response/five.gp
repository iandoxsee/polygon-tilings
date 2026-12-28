\\ PARI/GP 2.17.2. Rank upper bounds and exact subset certificates.
check(ok,label)=if(!ok,error(label));
curves()={
 for(i=1,2,for(j=1,2,
   my(a=if(i==1,3,5),b=if(i==1,1,5),d=if(j==1,1,5),
      E=ellinit([0,a*d,0,b*d^2,0]),rk=ellrank(E),T=elltors(E));
   check(rk[2]==0,"rank bound");
   check(T[1]==if(i==1,4,2),"torsion");
   my(points=vector(T[1],h,ellmul(E,T[3][1],h)));
   check(#Set(points)==T[1],"not cyclic");
   print("m=",5*i," d=",d," rank ",rk[1..2]," points ",points);
   for(h=1,#points,if(points[h][1]>0,
     check(i==1 && d==5 && points[h][1]==5,"positive coordinate")))
 ))
}

subset(N,v,x0,expected)={
 my(p=1000000000,z,g,t,u,B);
 p=N*(p\N)+1;while(!isprime(p),p+=N);
 z=znprimroot(p)^((p-1)/N);
 check(znorder(z)==N,"root order");
 g=ffgen(p^2,'g); B=List([1+0*g]);
 for(i=1,#v,
   t=2+x0^2*(2+z^v[i]+z^(-v[i]))+0*g;
   u=(t+sqrt(t^2-4))/2;
   check(u+1/u==t,"trace");
   for(j=1,#B,listput(B,B[j]*u)));
 print("n=",N," x=",x0," j=",v," prime ",p," distinct ",#Set(Vec(B))," of ",#B);
 check(#Set(Vec(B))==expected,"subset count")
}
modeset(N,orders)=select(j->setsearch(Set(orders),N/gcd(N,j)),[1..N/2-1]);
{  curves();
  subset(120,modeset(120,[3,4,6,8,12,30]),1,1536);
  subset(120,modeset(120,[3,4,5,6,8,12]),2,512);
  subset(72,modeset(72,[3,4,6,8,12,18]),4,1024);
  subset(30,modeset(30,[30]),1,15);
print("All four curves and all four subset tests passed.");
}
