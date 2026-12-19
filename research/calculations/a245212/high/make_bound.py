from pathlib import Path
s=Path("search.cpp").read_text().replace("[20]","[40]")
s=s[s.index('#include'):]
s=s.replace('using U=unsigned long;', '''using U=unsigned long;
using Wide=unsigned __int128;
int bits,tailSum[40];
Wide startBudget;
bool enough(U p,int e,Wide budget) {
  Wide z=1;
  for(int j=0;j<e;j++){
    if(__builtin_mul_overflow(z,(Wide)p,&z)||z>budget)return false;
  }
  return true;
}''')
s=s.replace('int w,U lo){', 'int w,U lo,Wide budget){')
s=s.replace('if(high>cap){', 'if(high>cap && enough(cap+1, tailSum[i], budget)){')
s=s.replace('U p=*it;', 'U p=*it;\n    if(!enough(p,tailSum[i],budget))break;')
s=s.replace('dfs(i+1,A*t.M,C*t.F,D*t.S,nw,p);','''Wide powe=1;
    for(int j=0;j<e;j++)powe*=p;
    dfs(i+1,A*t.M,C*t.F,D*t.S,nw,p,budget/powe);''')
s=s.replace('void pattern(int i,int left,int Enow){','void pattern(int i,int Enow,Wide budget,U lo,U ll,U qq){')
s=s.replace('if(left||Enow<0)','if(Enow<0)')
s=s.replace('oddtail[r]=0;', 'oddtail[r]=0; tailSum[r]=0;')
s=s.replace('oddtail[j]=oddtail[j+1]+(expn[j]&1);','oddtail[j]=oddtail[j+1]+(expn[j]&1);tailSum[j]=tailSum[j+1]+expn[j];')
s=s.replace('dfs(0,c+d,c,d,0,1);','dfs(0,c+d,c,d,0,1,startBudget);')
s=s[:s.index(' for(int e=max(1,left-')] + ''' // The next prime p_i exceeds a sum_{j<=i} e_j/(e_j+1).
 // Since this bound grows with e_i, we can stop once the next pattern
 // exceeds the residual budget using the smallest legal primes so far.
 for(U e=1;;e++){
   const U l2=ll*(e+1),q2=qq*(e+1)+ll*e;
   assert((Wide)a*q2<((Wide)1<<64));
   const U lb=max(lo,a*q2/l2);
   auto ptr=upper_bound(primes.begin(),primes.end(),lb);
   assert(ptr!=primes.end());
   U next=*ptr;
   if(!enough(next,e+r-i-1,budget))break;
   int E2=Enow+v2(e+2)-1;
   int more=r-i-1;
   // An exponent e contributes v_2(e+2)-1 <= 2(e-1)-1.
   int extra=max(0,(more-E2+1)/2);
   if(!enough(next,e+more+extra,budget))continue;
   Wide power=1;
   for(U k=0;k<e;k++)power*=next;
   expn[i]=e;pattern(i+1,E2,budget/power,next,l2,q2);
 }
}
int main(int argc,char**argv){
  if(argc<2)return 1;
  bits=atoi(argv[1]);
  assert(bits>=1 && bits<=120);
  int rmin=argc>2?atoi(argv[2]):4;
  int rmax=argc>3?atoi(argv[3]):39;
  cap=argc>4?atol(argv[4]):2000000;
  amin=argc>5?atoi(argv[5]):0;
  amax=argc>6?atoi(argv[6]):bits;
  assert(rmax<=39 && cap<=50000000 && cap>=10000 && amax<=bits);
  prime.assign(cap+1,true);prime[0]=prime[1]=false;
  for(U p=2;p<=cap;p++){
    if(!prime[p])continue;
    if(p>2)primes.push_back(p);
    for(U j=p*p;j<=cap;j+=p)prime[j]=false;
  }
  cout<<"bits="<<bits<<" r="<<rmin<<".."<<rmax<<" a="<<amin<<".."<<amax<<" cap="<<cap<<endl;
  Wide lowProd=1;
  for(r=1;r<=rmax;r++){
    if(lowProd>(((Wide)1<<bits)/primes[r-1])){cout<<"Remaining support impossible from odd primorial."<<endl;break;}
    lowProd*=primes[r-1];
    if(r<rmin)continue;
    for(a=amin;a<=amax;a++){
      h=a+1+v2(a+1);
      startBudget=(Wide)1<<(bits-a);
      if(startBudget<lowProd)break;
      pattern(0,0,startBudget,1,1,0);
      if(a%5==0)cout<<"r="<<r<<" a="<<a<<" sec="<<elapsed()<<" cum_patterns="<<patterns<<" nodes="<<nodes<<" last="<<last<<" candidates="<<candidates<<" hits="<<hits<<" cuts="<<cuts<<endl;
    }
    cout<<"r="<<r<<" done sec="<<elapsed()<<" cum_patterns="<<patterns<<" nodes="<<nodes<<" last="<<last<<" candidates="<<candidates<<" hits="<<hits<<" cuts="<<cuts<<endl;
  }
}
'''
Path("bounded.cpp").write_text("// g++ -O3 -std=c++17 bounded.cpp -lgmpxx -lgmp -o bounded\n// ./bounded bits [min_odd_support=4] [max_odd_support=39] [cap=2000000] [a_min=0] [a_max=bits]\n"+s)
