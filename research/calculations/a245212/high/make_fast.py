from pathlib import Path
s=Path('bounded.cpp').read_text().replace('bounded.cpp -lgmpxx -lgmp -o bounded','fast.cpp -o fast').replace('./bounded bits','./fast bits')
s=s.replace('#include <gmpxx.h>','#include <string>')
s=s.replace('using Z=mpz_class;', '')
s=s.replace('int bits,tailSum[40];','''using Z=Wide;
inline Wide mul(Wide a,Wide b){
  Wide c;
  if(__builtin_mul_overflow(a,b,&c))abort();
  return c;
}
inline Wide add(Wide a,Wide b){
  Wide c;
  if(__builtin_add_overflow(a,b,&c))abort();
  return c;
}
inline U narrow(Wide a){
  if(a>(Wide)~0UL)abort();
  return U(a);
}
ostream& operator<<(ostream &out,Wide a){
  if(a>9)out<<Wide(a/10);
  return out<<unsigned(a%10);
}
int bits,tailSum[40];''')
s=s.replace('bool enough(U p,','bool enough(Wide p,')
s=s.replace('t.M*=p; t.F+=t.M*(k+1); t.S+=t.M;', 't.M=mul(t.M,p); t.F=add(t.F,mul(t.M,k+1)); t.S=add(t.S,t.M);')
s=s.replace('t.M*=e+1;', 't.M=mul(t.M,e+1);')
s=s.replace('const Z K=(A-C)*l-D;', 'if(A<=C || mul(A-C,l)<=D)return;\n  const Z K=mul(A-C,l)-D;')
s=s.replace('const Z H=C*(l-L[i+1])+D;', 'const Z H=add(mul(C,l-L[i+1]),D);')
s=s[:s.index('    if(H<=K*lo)')]+'''    Z q=H/K;
    if(H%K){
      if(e==1)return;
      q=add(q,1);
    }
    if(q<=lo||!(q&1))return;
    if(e>1&&add(C,D)%q)return;
    if(!enough(q,e,budget))return;
    candidates++;
    Local t=local(q,e);
    if(add(mul(C,t.F),mul(D,t.S))==mul(A,t.M)){
      hits++;
      cout<<"HIT"; printpath(cout,i);
      cout<<" q="<<q<<endl;
    }
    return;
  }
'''+s[s.index('  // q_1 >'):]
s=s.replace('const Z high=k+(C*Q[i]+D*k)/K;','const Z high=add(k,add(mul(C,Q[i]),mul(D,k))/K);')
s=s.replace('U lim=min(cap,high.get_ui());','U lim=U(min(Z(cap),high));').replace('low.get_ui()', 'U(low)')
s=s.replace('dfs(i+1,A*t.M,C*t.F,D*t.S,nw,p,budget/powe);','dfs(i+1,mul(A,t.M),mul(C,t.F),mul(D,t.S),nw,p,budget/powe);')
s=s.replace('L[j]=(expn[j]+1)*L[j+1];','L[j]=narrow(mul(expn[j]+1,L[j+1]));')
s=s.replace('Q[j]=(expn[j]+1)*Q[j+1]+expn[j]*L[j+1];','Q[j]=narrow(add(mul(expn[j]+1,Q[j+1]),mul(expn[j],L[j+1])));')
s=s.replace('ell=min(ell,v2(expn[j]));prod*=1+expn[j]/2;', 'ell=min(ell,v2(expn[j]));prod=narrow(mul(prod,1+expn[j]/2));')
s=s.replace('const U l2=ll*(e+1),q2=qq*(e+1)+ll*e;','const U l2=narrow(mul(ll,e+1)),q2=narrow(add(mul(qq,e+1),mul(ll,e)));')
s=s.replace('assert(bits>=1 && bits<=120);', 'assert(bits>=1 && bits<=96);')
s=s.replace('assert((Wide)a*q2<((Wide)1<<64));', 'assert((Wide)a*q2<((Wide)1<<64));')
s=s.replace('  if(K<=0)return;','')
s=s.replace('int rmax=argc>3?atoi(argv[3]):39;','int rmax=argc>3?atoi(argv[3]):39;')
s=s.replace('cap=argc>4?atol(argv[4]):2000000;', 'cap=argc>4?atol(argv[4]):10000000;')
s=s.replace('cap=2000000','cap=10000000')
Path('fast.cpp').write_text(s)
