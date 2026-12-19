import sympy as s
n,r,k=s.symbols('n r k')
def fit(expr,f,m,v='n',deg=3):
 a=s.symbols('a0:'+str(deg+1))
 q=sum(a[i]*n**i for i in range(deg+1))
 A=f(q)
 eq=s.Poly(s.expand(expr-A),n)
 sol=s.solve(eq.all_coeffs(),a,dict=True)
 print(sol)
 if sol: print(s.factor(q.subs(sol[0])))
fit(4*(n-r)**2*(n-r-1)**2+(r+1)**3*(r+2),lambda q:(n+1)**2*q.subs(n,n+1)+(n-r)**2*q,0,deg=2)
# (j+1)C_{j+1}/C_j=2(2j+1) -> 2(2j+1)B(j+1)-jB(j)= (21j+8)/4 C_j²
# summand (j+k-1 choose k)^2, shift k-> k+1 multiplies (j+k)^2/(k+1)^2
fit(2*(2*r+1)*(r+n)**2-r**3,lambda q:(n+r)**2*q.subs(n,n+1)-n**2*q,0,deg=1)
