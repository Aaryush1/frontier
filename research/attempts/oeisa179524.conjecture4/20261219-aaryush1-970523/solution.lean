import FormalConjectures.OEIS.«179524»
/-!
# Integral binomial transform for A179524

The Laurent polynomial and the three entries of the logarithmic derivative
certificate are due to Callejas-bat (paper, section "The certificate",
https://github.com/Callejas-bat/oeis-a179524-conjecture4/tree/a1161ea0b7beb8d330e2cc8916e6e7121c2bf9b1/paper).
The reduction below uses a finite recurrence on powers of U and an integral
binomial transform. We never divide by a Laurent polynomial.
For a prior formalization using a different approach see PALOMAR-2026-12-04-000037.
-/
open Finset

namespace SunL
noncomputable section

abbrev E := ℤ × ℤ × ℤ
abbrev L := AddMonoidAlgebra ℤ E

def C : L →+ ℤ where
  toFun a := a.coeff 0
  map_add' a b := by simp
  map_zero' := by simp

def e (a : E) : L := AddMonoidAlgebra.of ℤ E (Multiplicative.ofAdd a)
lemma e_add (a b : E) : e a * e b = e (a+b) := by
  unfold e; rw [← map_mul]; rfl
lemma e_zero : e 0 = 1 := by rfl
lemma e_pow (a : E) (k : ℕ) : e a ^ k = e (k • a) := by
  induction k with
  | zero => simp [e_zero]
  | succ k ih => rw [pow_succ,ih,e_add,succ_nsmul]
lemma C_e (a : E) : C (e a) = if a=0 then 1 else 0 := by
  change (AddMonoidAlgebra.single a (1:ℤ)).coeff 0 = _
  simp [Finsupp.single_apply]
lemma C_int (n : ℤ) (p : L) : C ((n:L)*p) = n*C p := by
  rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,Int.cast_id]
lemma C_nat (n : ℕ) (p : L) : C ((n:L)*p) = n*C p := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

lemma L_ext (x y : L) (h : ∀ i, x.coeff i = y.coeff i) : x=y :=
  congrArg AddMonoidAlgebra.ofCoeff (Finsupp.ext h)

def D (d : E →+ ℤ) : L →+ L where
  toFun p := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.coeff.support
      (fun i => d i * p.coeff i)
      (by intro i h; exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)))
  map_add' a b := by apply L_ext; intro i; simp [mul_add]
  map_zero' := by apply L_ext; intro i; simp

lemma D_e (d : E →+ ℤ) (v : E) : D d (e v) = (d v:L)*e v := by
  rw [← zsmul_eq_mul]
  apply L_ext
  intro i
  change (D d (AddMonoidAlgebra.single v 1)).coeff i =
    (d v • (AddMonoidAlgebra.single v 1:L)).coeff i
  by_cases h : v=i
  · subst i; simp [D]
  · simp [D,Finsupp.single_apply,h]
lemma C_D (d : E →+ ℤ) (p : L) : C (D d p) = 0 := by
  change (D d p).coeff 0 = 0
  simp [D]
lemma D_mul (d : E →+ ℤ) (P Q : L) : D d (P*Q) = D d P * Q + P * D d Q := by
  induction P using AddMonoidAlgebra.induction_on with
  | of v =>
    change D d (e v*Q) = D d (e v)*Q+e v*D d Q
    induction Q using AddMonoidAlgebra.induction_on with
    | of w =>
      change D d (e v*e w) = D d (e v)*e w+e v*D d (e w)
      rw [e_add,D_e,D_e,D_e,map_add,Int.cast_add,← e_add]
      ring
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add]; ring
    | smul r x hx => rw [mul_smul_comm,map_zsmul,hx,map_zsmul,smul_add,mul_smul_comm,mul_smul_comm]
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add]; ring
  | smul r x hx => rw [smul_mul_assoc,map_zsmul,hx,map_zsmul,smul_add,smul_mul_assoc,smul_mul_assoc]

lemma D_one (d : E →+ ℤ) : D d 1 = 0 := by rw [← e_zero,D_e,map_zero,Int.cast_zero,zero_mul]
lemma D_int (d : E →+ ℤ) (n : ℤ) : D d (n:L) = 0 := by
  simpa [D_one,zsmul_eq_mul] using map_zsmul (D d) n (1:L)
lemma D_pow (d : E →+ ℤ) (f : L) (n : ℕ) :
    D d (f^(n+1)) = (n+1:L) * D d f * f^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),D_mul,ih,pow_succ,Nat.cast_succ]
    ring

end
end SunL

namespace SunL
noncomputable section
open Filter

def X := e (1,0,0)
def Y := e (0,1,0)
def Z := e (0,0,1)
def Bx := e (-1,0,0)
def By := e (0,-1,0)
def Bz := e (0,0,-1)
def U : L := -Y-2*X
def g : L := 1-U

lemma XX : X*Bx=1 := by rw [X,Bx,e_add,show ((1,0,0):E)+(-1,0,0)=0 by decide,e_zero]
lemma YY : Y*By=1 := by rw [Y,By,e_add,show ((0,1,0):E)+(0,-1,0)=0 by decide,e_zero]
lemma ZZ : Z*Bz=1 := by rw [Z,Bz,e_add,show ((0,0,1):E)+(0,0,-1)=0 by decide,e_zero]

lemma c_tail (p : L) : ∀ᶠ n : ℕ in atTop, C (p*U^n)=0 := by
  induction p using AddMonoidAlgebra.induction_on with
  | of a =>
    rcases a with ⟨v,w,r⟩
    refine eventually_atTop.mpr ⟨(-v-w).toNat+1,?_⟩
    intro n hn
    change C (e (v,w,r) * U^n)=0
    rw [U,sub_eq_add_neg,add_pow,mul_sum,map_sum]
    refine sum_eq_zero ?_
    intro i hi
    rw [mem_range] at hi
    rw [show e (v,w,r) * ((-Y)^i * (-(2*X))^(n-i) * (n.choose i:L)) =
      (((-1:ℤ)^i*(-2)^(n-i)*n.choose i:ℤ):L) * (e (v,w,r)*Y^i * X^(n-i)) by
        push_cast; ring, C_int,Y,X,e_pow,e_pow,e_add,e_add,C_e]
    have hh : (v,w,r) + i • ((0,1,0):E)+(n-i) • ((1,0,0):E) ≠ 0 := by
      intro h
      simp [Prod.ext_iff] at h
      omega
    rw [if_neg hh,mul_zero]
  | add a b ha hb =>
    filter_upwards [ha,hb] with i h k
    rw [add_mul,map_add,h,k,add_zero]
  | smul r x hx =>
    filter_upwards [hx] with i h
    rw [smul_mul_assoc,map_zsmul,h,smul_zero]

end
end SunL

namespace SunL
noncomputable section
open Filter

def χ (b : L) (i : ℕ) : ℤ := C (b*U^i)
def T (d : E →+ ℤ) (q : L) := D d q
def K (d : E →+ ℤ) (q : L) := q * D d U

lemma diff (d : E →+ ℤ) (q : L) (i : ℕ) :
    χ (T d q) (i+1) + (i+1:ℤ)*χ (K d q) i = 0 := by
  have h := C_D d (q*U^(i+1))
  rw [D_mul,D_pow,show q*((i+1:L)*D d U*U^i) = (((i+1:ℤ):L) * (K d q * U^i)) by
    unfold K; push_cast; ring,map_add,C_int] at h
  exact h

def bnd (B H : L) (i : ℕ) : ℤ := (i+1:ℤ)*χ B i-i*χ B (i+1)-(i+1:ℤ)*χ H i

lemma reduce_dvd (B H A J : L) (m : ℤ)
    (he : B*g^2 = H*g + A - (m:L)*J)
    (h0 : C H = 0)
    (hr : ∀ i : ℕ, χ H (i+1) + (i+1:ℤ)*χ A i=0) :
    m ∣ C B := by
  have shift (i : ℕ) : m ∣ bnd B H (i+1) - bnd B H i := by
    have h : B*U^i - (B*U^(i+1)+B*U^(i+1)) + B*U^(i+2) =
        H*U^i-H*U^(i+1)+A*U^i-(m:L)*(J*U^i) := by
      unfold g at he
      linear_combination U^i * he
    have h' := congrArg C h
    rw [map_add,map_sub,map_add,map_sub,map_add,map_sub,C_int] at h'
    use (i+1:ℤ)*χ J i
    have h'' := hr i
    unfold bnd χ at *
    push_cast
    linear_combination -(i+1:ℤ)*h' - h''
  have inductive_step (i : ℕ) : m ∣ bnd B H i - C B := by
    induction i with
    | zero => simp [bnd,χ,h0]
    | succ i ih =>
      rw [← sub_add_sub_cancel (bnd B H (i+1)) (bnd B H i) (C B)]
      exact dvd_add (shift i) ih
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((c_tail B).and (c_tail H))
  have h := inductive_step N
  simp only [bnd,χ,(hN N le_rfl).1,(hN N le_rfl).2,(hN (N+1) (by omega)).1,
    mul_zero,sub_zero,zero_sub,dvd_neg] at h
  exact h

def dx : E →+ ℤ := { toFun := fun v => v.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
def dy : E →+ ℤ := { toFun := fun v => v.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
def dz : E →+ ℤ := { toFun := fun v => v.2.2, map_zero' := rfl, map_add' := fun _ _ => rfl }
def divg (a b c : L) := D dx a + D dy b + D dz c
def dot (a b c P : L) := a * D dx P + b * D dy P + c * D dz P

lemma from_div (B a b c J : L) (m : ℤ)
    (he : B*g^2 = divg a b c*g + dot a b c U - (m:L)*J) : m ∣ C B := by
  apply reduce_dvd B _ _ _ m he
  · simp [divg,C_D]
  intro i
  have h := diff dx a i
  have j := diff dy b i
  have k := diff dz c i
  simp only [χ,divg,dot,T,K,add_mul,map_add] at *
  linear_combination h+j+k

lemma extraction (f a b c : L) (n : ℕ)
    (he : (3*f+20)*g^2 = divg a b c*f*g + f*dot a b c U - dot a b c f*g) :
    (n+2:ℤ) ∣ C ((3*f+20)*f^n) := by
  apply from_div _ (a*f^(n+1)) (b*f^(n+1)) (c*f^(n+1)) (dot a b c f * g * f^n) (n+2:ℤ)
  simp only [divg,dot] at he
  simp only [divg,dot,D_mul,D_pow,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  linear_combination f^n * he

end
end SunL

namespace SunL
noncomputable section
def lam := 2 * (1+Y) * (X*By-Bx)
def P := (1+Z) * (lam+Bz)
def f := P-1

-- The three Laurent polynomials in the certificate of Callejas-bat.
def ax := 4*X*(1+Y)-2*(1+Y)^2*Bx+3*g*Bz
def ay := 4*X*(Y-By)
def az := (6*X*(1+Y)^2*By+20*X+22*(1+Y))*(1+Z)+(1+Y-6*X)+(2*(1+Y)-6*X)*Bz
end
end SunL

namespace SunL
noncomputable section

lemma D_num (d : E →+ ℤ) (n : ℕ) [n.AtLeastTwo] : D d (ofNat(n):L)=0 := by
  simpa using D_int d (ofNat(n):ℤ)

lemma D_sq (d : E →+ ℤ) (a : L) : D d (a^2) = D d a*a + a*D d a := by
  rw [pow_two,D_mul]

lemma dxX : D dx X = X := by
  rw [X,D_e]
  change (((1 : ℤ):L) * X) = X
  simp
lemma dxBx : D dx Bx = -Bx := by
  rw [Bx,D_e]
  change (((-1 : ℤ):L) * Bx) = -Bx
  simp
lemma dxY : D dx Y = 0 := by
  rw [Y,D_e]
  change (((0 : ℤ):L) * Y) = 0
  simp
lemma dxBy : D dx By = 0 := by
  rw [By,D_e]
  change (((0 : ℤ):L) * By) = 0
  simp
lemma dxZ : D dx Z = 0 := by
  rw [Z,D_e]
  change (((0 : ℤ):L) * Z) = 0
  simp
lemma dxBz : D dx Bz = 0 := by
  rw [Bz,D_e]
  change (((0 : ℤ):L) * Bz) = 0
  simp
lemma dyX : D dy X = 0 := by
  rw [X,D_e]
  change (((0 : ℤ):L) * X) = 0
  simp
lemma dyBx : D dy Bx = 0 := by
  rw [Bx,D_e]
  change (((0 : ℤ):L) * Bx) = 0
  simp
lemma dyY : D dy Y = Y := by
  rw [Y,D_e]
  change (((1 : ℤ):L) * Y) = Y
  simp
lemma dyBy : D dy By = -By := by
  rw [By,D_e]
  change (((-1 : ℤ):L) * By) = -By
  simp
lemma dyZ : D dy Z = 0 := by
  rw [Z,D_e]
  change (((0 : ℤ):L) * Z) = 0
  simp
lemma dyBz : D dy Bz = 0 := by
  rw [Bz,D_e]
  change (((0 : ℤ):L) * Bz) = 0
  simp
lemma dzX : D dz X = 0 := by
  rw [X,D_e]
  change (((0 : ℤ):L) * X) = 0
  simp
lemma dzBx : D dz Bx = 0 := by
  rw [Bx,D_e]
  change (((0 : ℤ):L) * Bx) = 0
  simp
lemma dzY : D dz Y = 0 := by
  rw [Y,D_e]
  change (((0 : ℤ):L) * Y) = 0
  simp
lemma dzBy : D dz By = 0 := by
  rw [By,D_e]
  change (((0 : ℤ):L) * By) = 0
  simp
lemma dzZ : D dz Z = Z := by
  rw [Z,D_e]
  change (((1 : ℤ):L) * Z) = Z
  simp
lemma dzBz : D dz Bz = -Bz := by
  rw [Bz,D_e]
  change (((-1 : ℤ):L) * Bz) = -Bz
  simp

set_option maxHeartbeats 4800000 in
lemma certificate : (3*f+20)*g^2 = divg ax ay az*f*g + f*dot ax ay az U - dot ax ay az f*g := by
  unfold divg dot ax ay az f P lam g U
  simp only [D_num,D_one,D_sq,D_mul,map_add,map_neg,map_sub,
    dxX,dxBx,dxY,dxBy,dxZ,dxBz,dyX,dyBx,dyY,dyBy,dyZ,dyBz,dzX,dzBx,dzY,dzBy,dzZ,dzBz]
  linear_combination (8*Bx*Y^3*Z + 8*Bx*Y^3 + 24*Bx*Y^2*Z + 24*Bx*Y^2 + 24*Bx*Y*Z + 24*Bx*Y + 8*Bx*Z + 8*Bx - 24*By*X*Y^3*Z - 24*By*X*Y^3 - 72*By*X*Y^2*Z - 72*By*X*Y^2 - 40*By*X*Y*Z - 40*By*X*Y - 8*By*X*Z - 8*By*X - 8*By*Y^4*Z - 8*By*Y^4 - 32*By*Y^3*Z - 32*By*Y^3 - 24*By*Y^2*Z - 24*By*Y^2 + 72*Bz*X*Y*Z + 48*Bz*X*Y + 72*Bz*X*Z + 48*Bz*X + 24*Bz*Y^2*Z + 20*Bz*Y^2 + 48*Bz*Y*Z + 40*Bz*Y + 24*Bz*Z + 20*Bz + 16*X*Y^2*Z + 16*X*Y^2 + 48*X*Y*Z + 24*X*Y + 16*X*Z - 8*X + 8*Y^3*Z + 8*Y^3 + 32*Y^2*Z + 32*Y^2 + 24*Y*Z + 24*Y)*XX +
    (-16*By*X^3*Z - 16*By*X^3 - 16*By*X^2*Y*Z - 16*By*X^2*Y - 16*By*X^2*Z - 16*By*X^2 - 24*Bz*X^3*Z - 12*Bz*X^2*Y*Z^2 - 8*Bz*X^2*Y*Z + 8*Bz*X^2*Y - 24*Bz*X^2*Z^2 - 16*Bz*X^2*Z + 16*Bz*X^2 - 6*Bz*X*Y^2*Z^2 + 2*Bz*X*Y^2*Z + 4*Bz*X*Y^2 - 18*Bz*X*Y*Z^2 + 6*Bz*X*Y*Z + 12*Bz*X*Y - 18*Bz*X*Z^2 - 2*Bz*X*Z + 4*Bz*X + 24*X^3 + 12*X^2*Y*Z + 8*X^2*Y + 24*X^2*Z + 16*X^2 - 10*X*Y^2*Z - 18*X*Y^2 - 30*X*Y*Z - 54*X*Y + 2*X*Z - 14*X - 8*Y^3*Z - 8*Y^3 - 32*Y^2*Z - 32*Y^2 - 24*Y*Z - 24*Y)*YY +
    (-4*Bx*Y^3 - 12*Bx*Y^2 - 12*Bx*Y - 4*Bx - 24*By*X^3 - 12*By*X^2*Z - 16*By*X^2 - 6*By*X*Z - 2*By*X - 12*Bz*X^2 - 2*Bz*X*Y - 2*Bz*X + 2*Bz*Y^2 + 4*Bz*Y + 2*Bz - 24*X^3 - 12*X^2*Y*Z - 16*X^2*Y - 64*X^2*Z - 84*X^2 - 6*X*Y^2*Z - 2*X*Y^2 - 82*X*Y*Z - 50*X*Y - 82*X*Z - 50*X - 22*Y^2*Z - 17*Y^2 - 44*Y*Z - 34*Y - 22*Z - 17)*ZZ
end
end SunL

namespace SunL
noncomputable section

def h (n : ℕ) : ℤ :=
  if 2*(n/2)=n then (-4:ℤ)^(n/2)*(Nat.centralBinom (n/2):ℤ)^2 else 0

lemma mon (r : ℤ) (n i j : ℕ) (hj : j ≤ n) :
    C (e (0,0,r) * Y^i * (X*By)^j * Bx^(n-j)) =
      if 2*j=n ∧ i=j ∧ r=0 then 1 else 0 := by
  rw [X,Y,By,Bx,e_add (1,0,0),e_pow,e_pow,e_pow,e_add,e_add,e_add,C_e]
  congr 1
  simp [Prod.ext_iff]
  omega

lemma coeff_lam (r : ℤ) (n : ℕ) :
    C (e (0,0,r)*lam^n) = if r=0 then h n else 0 := by
  rw [lam,mul_pow,mul_pow,add_comm 1,sub_eq_add_neg,add_pow,add_pow,mul_sum,mul_sum,mul_sum,map_sum]
  have term (i j : ℕ) (hj : j ∈ range (n+1)) :
      C (e (0,0,r)*(2^n*(Y^i * 1^(n-i) * (n.choose i:L))*
        ((X*By)^j*(-Bx)^(n-j)*(n.choose j:L)))) =
      (2^n*(n.choose i:ℤ)*(-1)^(n-j)*(n.choose j:ℤ)) *
        (if 2*j=n ∧ i=j ∧ r=0 then 1 else 0) := by
    rw [← mon r n i j (by rw [mem_range] at hj; omega),← C_int]
    congr 1
    push_cast
    ring
  rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
  · rw [sum_mul,mul_sum,map_sum]
    rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
    · rw [term _ _ (mem_range.mpr (by omega))]
      by_cases he : 2*(n/2)=n
      · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2,he.symm⟩
        simp only [Nat.mul_div_cancel_left _ (by decide : 0<2),true_and,h,ite_true]
        rw [show 2*k-k=k by omega, ← Nat.centralBinom, pow_mul,
          show (-4:ℤ)=(-1)*4 by norm_num, mul_pow]
        split <;> ring
      · simp [h,he]
    · intro i _ hi
      rw [term _ _ (mem_range.mpr (by omega)),if_neg (by tauto),mul_zero]
  · intro j hj hn
    rw [sum_mul,mul_sum,map_sum]
    apply sum_eq_zero
    intro i _
    rw [term _ j hj,if_neg (by omega),mul_zero]

end
end SunL

namespace SunL
noncomputable section

lemma coeff_P (n : ℕ) : C (P^n) = ∑ j ∈ range (n+1), (n.choose j:ℤ)^2 * h j := by
  rw [P,mul_pow,add_comm 1,add_pow,add_pow,mul_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [sum_mul,map_sum]
  have term (i : ℕ) :
      C (Z^i * 1^(n-i) * (n.choose i:L) * (lam^j * Bz^(n-j) * (n.choose j:L))) =
      ((n.choose i:ℤ)*n.choose j) * (if (i:ℤ) - (n-j:ℕ) = 0 then h j else 0) := by
    rw [← coeff_lam, ← C_int]
    congr 1
    have he : e (0,0,(i:ℤ)-(n-j:ℕ)) = Z^i * Bz^(n-j) := by
      rw [Z,Bz,e_pow,e_pow,e_add]
      congr 1
      simp [sub_eq_add_neg]
    rw [he]
    push_cast
    ring
  rw [sum_eq_single_of_mem (n-j) (mem_range.mpr (by omega))]
  · rw [term,sub_self,if_pos rfl,Nat.choose_symm (show j ≤ n by omega),pow_two]
  intro i _ hi
  rw [term,if_neg (by omega),mul_zero]

lemma pairs (n t : ℕ) : (∑ j ∈ range (2*t), (n.choose j:ℤ)^2*h j) =
    ∑ k ∈ range t, (-4:ℤ)^k*(n.choose k:ℤ)^2*((n-k).choose k:ℤ)^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    have h0 : h (2*t+1)=0 := if_neg (by omega)
    have h2 : h (2*t)=(-4:ℤ)^t*(Nat.centralBinom t:ℤ)^2 := by
      simp [h]
    have a := Nat.choose_mul (n:=n) (k:=2*t) (s:=t) (by omega)
    rw [show 2*t-t=t by omega,← Nat.centralBinom] at a
    rw [h0,mul_zero,add_zero,h2]
    have e := congrArg (Nat.cast : ℕ → ℤ) a
    push_cast at e
    rw [mul_left_comm ((n.choose (2*t):ℤ)^2), ← mul_pow,e,mul_pow]
    ring

lemma actual (n : ℕ) : C (P^n) = OeisA179524.a n := by
  rw [coeff_P,OeisA179524.a, ← pairs]
  refine sum_subset (range_mono (by omega)) ?_
  intro i _ hi
  rw [mem_range] at hi
  simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]

end
end SunL

namespace SunL
noncomputable section

def b (r : ℕ) := C (f^r)
def wt (r : ℕ) := (20*(r:ℤ)+17)*b r+20*r*b (r-1)

lemma C_P (n : ℕ) : C (P^n) = ∑ i ∈ range (n+1), b i * n.choose i := by
  have he : P=f+1 := by rw [f,sub_add_cancel]
  conv => lhs; rw [he,add_pow,map_sum]
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one,mul_comm,C_nat,mul_comm]
  rfl

lemma row (n : ℕ) :
    (20*(n:ℤ)+17)*C (P^n) = ∑ i ∈ range (n+1), wt i * n.choose i := by
  rw [C_P,mul_sum]
  have second : (∑ i ∈ range (n+1),20*(i:ℤ)*b (i-1)*n.choose i) =
      ∑ i ∈ range (n+1),20*((n:ℤ)-i)*b i*n.choose i := by
    rw [sum_range_succ',sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n i)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show i ≤ n from by rw [mem_range] at hi; omega),
        Nat.cast_add_one] at h
      rw [Nat.add_sub_cancel,Nat.cast_add_one]
      linear_combination 20*b i*h
    · simp
  simp only [wt,add_mul ((_+17)*b _) (20*_*b _)]
  rw [sum_add_distrib,second,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma transform (n : ℕ) :
    ∑ j ∈ range n, (20*(j:ℤ)+17)*C (P^j) =
      ∑ i ∈ range n, wt i * n.choose (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, row n, sum_range_succ, sum_range_succ]
    simp only [Nat.choose_succ_succ,Nat.choose_eq_zero_of_lt
      (show n < n+1 by omega),Nat.cast_add,add_zero,mul_add,sum_add_distrib]
    ring

lemma finish (n : ℕ) (hn : 1 ≤ n) (hw : ∀ r : ℕ, ((r:ℤ)+1) ∣ wt r) :
    (n:ℤ) ∣ ∑ j ∈ range n, (20*(j:ℤ)+17)*C (P^j) := by
  rw [transform]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨z,hz⟩ := hw i
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n i)
  push_cast at h
  use z * n.choose i
  rw [hz,Nat.cast_succ]
  linear_combination -z*h
end
end SunL

namespace SunL
noncomputable section

theorem wt_dvd (r : ℕ) : ((r:ℤ)+1) ∣ wt r := by
  cases r with
  | zero => simp
  | succ r =>
    have h := extraction f ax ay az r certificate
    have he : 3*C (f^(r+1))+20*C (f^r) = C ((3*f+20)*f^r) := by
      rw [add_mul,mul_assoc, ← pow_succ',map_add]
      simpa using (congrArg₂ (·+·) (C_int 3 (f^(r+1))) (C_int 20 (f^r))).symm
    rw [← he] at h
    obtain ⟨x,hx⟩ := h
    use 20*(b (r+1)+b r)-x
    rw [wt,Nat.add_sub_cancel,Nat.cast_succ]
    unfold b
    linear_combination -hx

end
end SunL

namespace OpenProblemsAttempt
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * OeisA179524.a k) := by
  simpa only [SunL.actual] using SunL.finish n hn SunL.wt_dvd
end OpenProblemsAttempt

