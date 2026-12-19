import FormalConjectures.OEIS.«229232»

/-!
# Cyclic orderings with primitive shifted products

The labels for the nonzero elements are drawn from a cyclic group. A collision
of two permitted sums, one with unit difference, gives a tour by an explicit
ladder construction. A triangular rank argument forces such a collision except
for short tours and a small list of directly checkable fields.
-/

namespace SunCycle

variable {n : ℕ}

def Hit (S : Finset (ZMod n)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, IsUnit (y-x) ∧ ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ x+y-z ∈ S

def Pairs (S : Finset (ZMod n)) : Prop :=
  ∃ f : S ≃ S, ∀ x : S, IsUnit ((f x : ZMod n) - (x : ZMod n))

noncomputable def Edges (S : Finset (ZMod n)) : Finset (ZMod n × ZMod n) := by
  classical
  exact (S ×ˢ S).filter (fun z => IsUnit (z.2-z.1))

def Circular [NeZero n] (S : Finset (ZMod n)) : Prop :=
  ∃ a : Fin n ≃ ZMod n, ∀ i : Fin n,
    a i + a ⟨(i.val+1)%n, Nat.mod_lt _ (NeZero.pos _)⟩ ∈ S

end SunCycle

namespace SunCycle

/-- Edges of a line with a longer jump D and one closing edge. -/
def Link (D x y : ℕ) : Prop :=
  x+1=y ∨ y+1=x ∨ x+D=y ∨ y+D=x ∨ (x=0 ∧ y+1=D) ∨ (y=0 ∧ x+1=D)

variable {D x y z w n i : ℕ} {l r : List ℕ}

lemma Link.symm (h : Link D x y) : Link D y x := by unfold Link at *; tauto

/-- A path visiting exactly the entries of a specified list, with two fixed ends. -/
def Route (D x y : ℕ) (l : List ℕ) : Prop :=
  ∃ t : List ℕ, t.Perm l ∧ t.head? = some x ∧ t.getLast? = some y ∧ t.IsChain (Link D)

lemma Route.reorder (h : Route D x y l) (he : l.Perm r) : Route D x y r := by
  obtain ⟨t,ht,hx,hy,hc⟩ := h
  exact ⟨t,ht.trans he,hx,hy,hc⟩

lemma Route.join (h : Route D x y l) (k : Route D z w r) (e : Link D y z) :
    Route D x w (l++r) := by
  obtain ⟨s,hs,hx,hy,hc⟩ := h
  obtain ⟨t,ht,hz,hw,hd⟩ := k
  refine ⟨s++t,hs.append ht,by simp [hx],by simp [hw],hc.append hd ?_⟩
  simpa [hy,hz] using e

lemma Route.single (D x : ℕ) : Route D x x [x] :=
  ⟨[x],.refl _,rfl,rfl,by simp⟩

lemma Route.reverse (h : Route D x y l) : Route D y x l := by
  obtain ⟨s,hs,hx,hy,hc⟩ := h
  refine ⟨s.reverse,(List.reverse_perm _).trans hs,by rwa [List.head?_reverse],
    by rwa [List.getLast?_reverse],?_⟩
  rw [List.isChain_reverse]
  exact hc.imp fun _ _ e => e.symm

def span (s t : ℕ) := List.range' s (t-s)

lemma span_cat {s t u : ℕ} (h : s ≤ t) (k : t ≤ u) :
    span s t ++ span t u = span s u := by
  simp only [span]
  conv_lhs => rhs; arg 1; rw [← Nat.add_sub_of_le h]
  rw [List.range'_append_1,show t-s+(u-t)=u-s by omega]

lemma span_1 (s : ℕ) : span s (s+1) = [s] := by simp [span]

lemma span_2 (s : ℕ) : span s (s+2) = [s,s+1] := by
  rw [← span_cat (by omega : s ≤ s+1) (by omega : s+1 ≤ s+2),span_1,span_1]
  rfl

lemma interval_route (D s t : ℕ) (h : s < t) : Route D s (t-1) (span s t) := by
  refine ⟨_,.refl _,?_,?_,?_⟩
  · rw [span,List.head?_range',if_neg (by omega)]
  · rw [span,List.getLast?_range',if_neg (by omega),show s+(t-s)=t by omega]
  · exact (List.isChain_range' _ _ _).imp fun _ _ e => Or.inl e.symm

/-- Insert a pair into every other edge of a path between s and s+2k. -/
lemma paired_route (D s k : ℕ) :
    Route D s (s+2*k) (span s (s+2*k+1) ++ span (s+D) (s+D+2*k)) := by
  induction k generalizing s with
  | zero => simpa [span] using Route.single D s
  | succ k ih =>
    have h := (Route.single D s).join (Route.single D (s+D)) (by unfold Link; omega)
    have g := h.join (Route.single D (s+D+1)) (by unfold Link; omega)
    have u := g.join (Route.single D (s+1)) (by unfold Link; omega)
    have v := u.join (ih (s+2)) (by unfold Link; omega)
    rw [show s+2*(k+1)=s+2+2*k by omega,
      ← span_cat (by omega : s ≤ s+2) (by omega : s+2 ≤ s+2+2*k+1),
      ← span_cat (by omega : s+D ≤ s+D+2) (by omega : s+D+2 ≤ s+D+2*(k+1)),
      span_2,span_2,show s+D+2*(k+1) = s+2+D+2*k by omega,
      show s+D+2 = s+2+D by omega]
    apply v.reorder
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega

/-- Open an ordinary edge halfway along the first row of a cycle. -/
lemma open_route (D s k : ℕ) (hs : s = 0 ∨ Link D 0 s) (hd : 2*k+2 ≤ D) :
    Route D (s+2*k) (s+2*k+1) (span 0 (s+D+2*k)) := by
  have h := paired_route D s k
  have g := interval_route D (s+2*k+1) (s+D) (by omega)
  have h' : Route D (if s=0 then 0 else s-1) (s+2*k)
      (span 0 (s+2*k+1) ++ span (s+D) (s+D+2*k)) := by
    by_cases h0 : s = 0
    · simpa only [h0,if_true] using h
    rw [if_neg h0,← span_cat (Nat.zero_le s) (by omega : s ≤ s+2*k+1),List.append_assoc]
    exact (interval_route D 0 s (by omega)).reverse.join h (hs.resolve_left h0)
  have v := g.join h' (by split <;> unfold Link <;> omega)
  apply v.reverse.reorder
  rw [← span_cat (by omega : 0 ≤ s+D) (by omega : s+D ≤ s+D+2*k),
    ← span_cat (by omega : 0 ≤ s+2*k+1) (by omega : s+2*k+1 ≤ s+D),
    List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

def Good (D n : ℕ) : Prop :=
  ∃ i, n ≤ i+D ∧ i+1 < n ∧ Route D i (i+1) (span 0 n)

lemma base_cycle (D s k : ℕ) (hD : 3 ≤ D)
    (hs : s=0 ∨ Link D 0 s) (hd : 2*k ≤ D) : Good D (s+D+2*k) := by
  cases k with
  | zero =>
    simp only [mul_zero,add_zero]
    exact ⟨s,by omega,by omega,by simpa using open_route D s 0 hs (by omega)⟩
  | succ k =>
    let v := s+D+2*k
    have h := open_route D s k hs (by omega)
    have g := (Route.single D v).join h (by unfold Link v; omega)
    have u := g.join (Route.single D (v+1)) (by unfold Link v; omega)
    rw [show s+D+2*(k+1)=v+2 by unfold v; omega]
    refine ⟨v,by omega,by omega,u.reorder ?_⟩
    rw [← span_cat (Nat.zero_le v) (by omega : v ≤ v+2),span_2,List.perm_iff_count]
    intro a
    dsimp [v]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega

/-- Splice in two rows of D consecutive vertices along a horizontal edge. -/
lemma grow_cycle (D n : ℕ) (hD : 3 ≤ D) (h : Good D n) : Good D (n+2*D) := by
  obtain ⟨i,hi,hj,hp⟩ := h
  have A := interval_route D n (i+D+1) (by omega)
  have B := interval_route D (i+D+1) (n+D) (by omega)
  have C := interval_route D (n+D+1) (n+2*D) (by omega)
  have hA := (Route.single D (n+D)).join A (by unfold Link; omega)
  have hAB := (hA.join hp (by unfold Link; omega)).join B (by unfold Link; omega)
  have hABC := hAB.join C.reverse (by unfold Link; omega)
  refine ⟨n+D,by omega,by omega,hABC.reorder ?_⟩
  rw [← span_cat (Nat.zero_le n) (by omega : n ≤ n+2*D),
    ← span_cat (by omega : n ≤ n+D) (by omega : n+D ≤ n+2*D),
    ← span_cat (by omega : n ≤ i+D+1) (by omega : i+D+1 ≤ n+D),
    ← span_cat (by omega : n+D ≤ n+D+1) (by omega : n+D+1 ≤ n+2*D),
    span_1,List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

theorem good_cycle (D n : ℕ) (hD : 3 ≤ D) (ho : D%2=1) (hn : D ≤ n) : Good D n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : 3*D ≤ n
    · have h := grow_cycle D (n-2*D) hD (ih _ (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 2*D ≤ n)] at h
    by_cases hs : n < 2*D
    · by_cases he : (n-D)%2=0
      · rw [show n=0+D+2*((n-D)/2) by omega]
        exact base_cycle D 0 _ hD (.inl rfl) (by omega)
      · rw [show n=1+D+2*((n-D)/2) by omega]
        exact base_cycle D 1 _ hD (.inr (by unfold Link; omega)) (by omega)
    · by_cases he : n%2=0
      · rw [show n=D+D+2*((n-2*D)/2) by omega]
        exact base_cycle D D _ hD (.inr (by unfold Link; omega)) (by omega)
      · rw [show n=D-1+D+2*((n+1-2*D)/2) by omega]
        exact base_cycle D (D-1) _ hD (.inr (by unfold Link; omega)) (by omega)

end SunCycle

namespace SunCycle

/-- The ordinary folded path. Every successive pair sums to zero or one. -/
def zig (i : ℕ) : ℤ :=
  if i%2=0 then -((i/2:ℕ):ℤ) else (((i+1)/2:ℕ):ℤ)

lemma zig_inj {n i j : ℕ} (hi : i<n) (hj : j<n)
    (h : (zig i : ZMod n) = (zig j : ZMod n)) : i=j := by
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at h
  by_cases hn : zig j-zig i=0
  · unfold zig at hn
    split_ifs at hn <;> omega
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp h)
  unfold zig at ht
  split_ifs at ht <;> omega

lemma zig_sum {n i j k : ℕ} (hk : 2 ≤ k) (he : Link (2*k-1) i j) :
    let z := (zig i : ZMod n) + (zig j : ZMod n)
    z=0 ∨ z=1 ∨ z=k ∨ z=1-k := by
  have h : zig i + zig j = 0 ∨ zig i + zig j = 1 ∨
      zig i + zig j = k ∨ zig i + zig j = 1-k := by
    unfold Link at he
    unfold zig
    split_ifs <;> omega
  dsimp only
  rw [← Int.cast_add]
  rcases h with h|h|h|h <;> rw [h] <;> simp

/-- When 0,1,k,1-k are available as sums, there is a cyclic permutation. -/
theorem folded {n : ℕ} [NeZero n] (k : ℕ) (hk : 2 ≤ k) (hkn : 2*k ≤ n+1) :
    ∃ a : Fin n ≃ ZMod n, ∀ i : Fin n,
      let z := a i + a ⟨(i.val+1)%n,Nat.mod_lt _ (NeZero.pos _)⟩
      z=0 ∨ z=1 ∨ z=k ∨ z=1-k := by
  obtain ⟨i,_,_,t,hp,hx,hy,hc⟩ :=
    good_cycle (2*k-1) n (by omega) (by omega) (by omega)
  rw [show span 0 n = List.range n by rw [List.range_eq_range',span,Nat.sub_zero]] at hp
  have hlen : t.length = n := hp.length_eq.trans List.length_range
  have hnd : t.Nodup := hp.nodup_iff.mpr List.nodup_range
  let pick (u : Fin n) := t.get (u.cast hlen.symm)
  have hpick (u : Fin n) : pick u < n :=
    List.mem_range.mp (hp.mem_iff.mp (List.get_mem _ _))
  let f (u : Fin n) := (zig (pick u) : ZMod n)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u v h => ?_, by simp [ZMod.card]⟩
    have he := hnd.get_inj_iff.mp (zig_inj (hpick u) (hpick v) h)
    exact Fin.cast_injective _ he
  refine ⟨Equiv.ofBijective f hf, fun u => zig_sum hk ?_⟩
  simp only [pick,List.get_eq_getElem,Fin.val_cast]
  by_cases h : u.val+1<n
  · simpa only [Nat.mod_eq_of_lt h] using hc.getElem u.val (by omega)
  · have hne : t ≠ [] := by intro e; simp [e] at hx
    rw [List.head?_eq_some_head hne,List.head_eq_getElem] at hx
    rw [List.getLast?_eq_some_getLast hne,List.getLast_eq_getElem] at hy
    simp only [show (u.val+1)%n=0 by rw [show u.val+1=n by omega,Nat.mod_self]]
    simp only [show u.val=t.length-1 by omega,
      Option.some.inj hx,Option.some.inj hy]
    unfold Link
    omega

end SunCycle

namespace SunCycle

variable {n : ℕ} [NeZero n] {S : Finset (ZMod n)} {x y z t d : ZMod n}

/-- By reversing a primitive difference if necessary, its first endpoint is even. -/
lemma orient (x y : ZMod n) : (∃ t, t+t=x) ∨ (∃ t, t+t=y) ∨ ¬ IsUnit (y-x) := by
  by_cases h : IsUnit (y-x)
  · obtain ⟨u,hu⟩ := h
    let r := (↑u⁻¹ : ZMod n) * x
    have hr : (u : ZMod n) * (r.val : ZMod n) = x := by
      rw [ZMod.natCast_zmod_val]
      simp [r,← mul_assoc]
    by_cases he : r.val%2=0
    · refine .inl ⟨u * ((r.val/2:ℕ) : ZMod n),?_⟩
      rw [← mul_add,← Nat.cast_add,show r.val/2+r.val/2=r.val by omega,hr]
    · refine .inr (.inl ⟨u * (((r.val+1)/2:ℕ) : ZMod n),?_⟩)
      rw [← mul_add,← Nat.cast_add,show (r.val+1)/2+(r.val+1)/2=r.val+1 by omega,
        Nat.cast_add,Nat.cast_one,mul_add,mul_one,hr,hu]
      abel
  exact .inr (.inr h)

/-- Transfer a cycle along an affine change of coordinates. -/
lemma affine (hd : IsUnit d) (t : ZMod n) (a : Fin n ≃ ZMod n)
    (ha : ∀ i : Fin n,
      t+t+d*(a i+a ⟨(i.val+1)%n,Nat.mod_lt _ (NeZero.pos _)⟩) ∈ S) :
    Circular S := by
  let f (r : ZMod n) := t + d*r
  have hf : Function.Injective f := fun _ _ h => hd.mul_left_cancel (add_left_cancel h)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨a.trans e, fun i => ?_⟩
  have h := ha i
  rw [mul_add,add_add_add_comm] at h
  exact h

lemma rescale (hd : IsUnit d) (ht : t+t=x) (hx : x ∈ S) (hy : x+d ∈ S)
    (k : ZMod n) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hz : x+d*k ∈ S) (hw : x+d*(1-k) ∈ S) : Circular S := by
  have hk : 2 ≤ k.val := by
    by_contra! h
    rcases show k.val=0 ∨ k.val=1 by omega with h|h
    · exact hk0 (by rw [← ZMod.natCast_zmod_val k,h,Nat.cast_zero])
    · exact hk1 (by rw [← ZMod.natCast_zmod_val k,h,Nat.cast_one])
  obtain ⟨m,hm,hmn,hmk⟩ : ∃ m : ℕ, 2 ≤ m ∧ 2*m ≤ n+1 ∧
      ((m : ZMod n)=k ∨ (m : ZMod n)=1-k) := by
    by_cases h : 2*k.val ≤ n+1
    · exact ⟨_,hk,h,.inl (ZMod.natCast_zmod_val _)⟩
    have hlt := k.val_lt
    refine ⟨n+1-k.val,by omega,by omega,.inr ?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add,
      ZMod.natCast_zmod_val]
  obtain ⟨a,ha⟩ := folded m hm hmn
  refine affine hd t a fun i => ?_
  rw [ht]
  rcases ha i with h|h|h|h
  · rwa [h,mul_zero,add_zero]
  · rwa [h,mul_one]
  · rcases hmk with e|e <;> rwa [h,e]
  · rcases hmk with e|e
    · rwa [h,e]
    · rwa [h,e,sub_sub_cancel]

lemma oriented_hit (hd : IsUnit (y-x)) (ht : t+t=x) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (h0 : z ≠ x) (h1 : z ≠ y) (hw : x+y-z ∈ S) : Circular S := by
  obtain ⟨d,hd⟩ := hd
  let k := (↑d⁻¹ : ZMod n)*(z-x)
  have h : (d : ZMod n)*k = z-x := by simp [k,← mul_assoc]
  refine rescale d.isUnit ht hx (by rwa [hd,add_sub_cancel]) k ?_ ?_ ?_ ?_
  · intro hk
    rw [hk,mul_zero] at h
    exact h0 (sub_eq_zero.mp h.symm)
  · intro hk
    rw [hk,mul_one,hd] at h
    exact h1 (sub_left_inj.mp h.symm)
  · rwa [h,add_sub_cancel]
  · rwa [mul_sub,mul_one,h,hd,show x+(y-x-(z-x))=x+y-z by abel]

theorem Hit.circular (h : Hit S) : Circular S := by
  obtain ⟨x,hx,y,hy,hd,z,hz,h0,h1,hw⟩ := h
  rcases orient x y with ⟨t,ht⟩|⟨t,ht⟩|hn
  · exact oriented_hit hd ht hx hy hz h0 h1 hw
  · rw [add_comm x y] at hw
    exact oriented_hit (by simpa using hd.neg) ht hy hx hz h1 h0 hw
  · exact (hn hd).elim

end SunCycle

namespace SunCycle

variable {n : ℕ} [NeZero n] {S : Finset (ZMod n)}

lemma sum_odd {a b : ZMod n} (hu : IsUnit (b-a)) (he : 2 ∣ n) : (a+b).val%2=1 := by
  have hc : (b-a).val.Coprime n := by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact hu
  have ho := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hc.of_dvd_right he))
  rw [show a+b=b-a+(a+a) by abel,ZMod.val_add,ZMod.val_add,Nat.mod_mod_of_dvd _ he,
      Nat.add_mod,Nat.mod_mod_of_dvd _ he,ho]
  omega

/-- Without a collision, a sum determines its unordered pair. For even n,
only odd sums occur and one bit of the encoding is free for orientation. -/
lemma no_hit_bound (h : ¬ Hit S) :
    (Edges S).card ≤ if 2 ∣ n then n else 2*n := by
  classical
  let code (x : ZMod n × ZMod n) :=
    let r := (x.1+x.2).val
    if x.1.val ≤ x.2.val then r else if 2 ∣ n then r-1 else r+n
  rw [← Finset.card_range (if 2 ∣ n then n else 2*n)]
  apply Finset.card_le_card_of_injOn code
  · rintro ⟨a,b⟩ _
    apply Finset.mem_range.mpr
    have ht := (a+b).val_lt
    dsimp only [code]
    split_ifs <;> omega
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    simp only [Edges,Finset.mem_coe,Finset.mem_filter,Finset.mem_product] at hab hcd
    obtain ⟨⟨ha,hb⟩,hu⟩ := hab
    obtain ⟨⟨hc,hd⟩,hv⟩ := hcd
    dsimp only [code] at eq
    have hl := (a+b).val_lt
    have hr := (c+d).val_lt
    have hcode : (a+b).val=(c+d).val ∧ (a.val ≤ b.val ↔ c.val ≤ d.val) := by
      by_cases he : 2 ∣ n
      · have h1 := sum_odd hu he
        have h2 := sum_odd hv he
        simp only [if_pos he] at eq
        split_ifs at eq <;> omega
      · simp only [if_neg he] at eq
        split_ifs at eq <;> omega
    have heq := ZMod.val_injective _ hcode.1
    have hc' : c=a ∨ c=b := by
      by_contra! hne
      exact h ⟨a,ha,b,hb,hu,c,hc,hne.1,hne.2,by rwa [heq,add_sub_cancel_left]⟩
    rcases hc' with rfl|rfl
    · rw [add_right_inj] at heq
      rw [heq]
    · rw [add_comm a,add_right_inj] at heq
      subst d
      have hav := hcode.2
      rw [ZMod.val_injective n (show a.val=c.val by omega)]

end SunCycle

namespace SunCycle

/-- A rational representative of a residue after reduction modulo a prime divisor. -/
private def triRes {n : ℕ} (x : ZMod n) (p : ℕ) : ℚ :=
  ((x.val : ZMod p).val : ℚ)

private lemma triRes_eq {n : ℕ} [NeZero n] (x y : ZMod n)
    {p : ℕ} (hp : p ∈ n.primeFactors) :
    triRes y p = triRes x p ↔ p ∣ (y-x).val := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have : NeZero p := ⟨hp.ne_zero⟩
  let g := ZMod.castHom hd (ZMod p)
  have hg (z : ZMod n) : g z = (z.val : ZMod p) := by
    rw [← map_natCast g, ZMod.natCast_zmod_val]
  rw [← ZMod.natCast_eq_zero_iff, ← hg, map_sub, sub_eq_zero, hg, hg]
  unfold triRes
  rw [Nat.cast_inj, (ZMod.val_injective p).eq_iff]

private lemma tri_nonzero {n : ℕ} [NeZero n] (x y : ZMod n) :
    (∏ p ∈ n.primeFactors, (-triRes x p + triRes y p)) ≠ 0 ↔ IsUnit (y-x) := by
  have hu : IsUnit (y-x) ↔ Nat.Coprime (y-x).val n := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  rw [Finset.prod_ne_zero_iff, hu]
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hm := Nat.mem_primeFactors.mpr ⟨hp, h2, NeZero.ne n⟩
    exact h p hm (by rw [neg_add_eq_sub, sub_eq_zero, triRes_eq x y hm]; exact h1)
  · intro h p hp hz
    rw [neg_add_eq_sub, sub_eq_zero, triRes_eq x y hp] at hz
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact hpp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hz hpn)

/-- Expanding the product of residue differences gives a factorization through
the powerset of the prime divisors. The triangular minor has full rank. -/
theorem tri_bound {n : ℕ} [NeZero n] {k : ℕ} (x y : Fin k → ZMod n)
    (hdiag : ∀ i, IsUnit (y i - x i)) (hzero : ∀ i j, i < j → ¬ IsUnit (y j - x i)) :
    k ≤ 2^n.primeFactors.card := by
  let P := n.primeFactors
  let A : Matrix (Fin k) (↥P.powerset) ℚ := Matrix.of fun i t =>
    ∏ p ∈ t.val, -triRes (x i) p
  let B : Matrix (↥P.powerset) (Fin k) ℚ := Matrix.of fun t j =>
    ∏ p ∈ P \ t.val, triRes (y j) p
  have he (i j : Fin k) : (A * B) i j ≠ 0 ↔ IsUnit (y j - x i) := by
    rw [Matrix.mul_apply, ← tri_nonzero, Finset.prod_add]
    have heq := Finset.sum_coe_sort P.powerset (fun t =>
      (∏ p ∈ t, -triRes (x i) p) * ∏ p ∈ P \ t, triRes (y j) p)
    exact iff_of_eq (congrArg (· ≠ 0) heq)
  have ht : (A * B).IsLowerTriangular := by
    intro i j hij
    by_contra h
    exact hzero i j hij ((he i j).mp h)
  have hn : (A * B).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ ht, Finset.prod_ne_zero_iff]
    exact fun i _ => (he i i).mpr (hdiag i)
  have hb := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin, Fintype.card_coe,
    Finset.card_powerset] at hb
  exact hb

end SunCycle

namespace SunCycle
open Finset

def TriFree {α : Type*} (p : α → α → Prop) (s : Finset α) (r : ℕ) : Prop :=
  ∀ f : Fin (r+1) → α, (∀ i, f i ∈ s) → (∀ i j, i < j → ¬ p (f i) (f j)) → False

lemma step_degree (r m d e : ℕ) (h : m^2 ≤ r * e) :
    (d+m)^2 ≤ (r+1) * (d^2 + e) := by
  by_cases hr : r=0
  · simp [hr] at h ⊢
    simp [h]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr)
  nlinarith only [Nat.mul_le_mul_left (r+1) h,sq_nonneg ((r:ℤ)*d-m)]

theorem degree_bound {α : Type*} [DecidableEq α] (p : α → α → Prop) [DecidableRel p]
    (r : ℕ) (s : Finset α) (h : TriFree p s r) :
    s.card^2 ≤ r * ∑ x ∈ s, (s.filter (p x)).card := by
  induction r generalizing s with
  | zero =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      exact (h (fun _ => x) (fun _ => hx) (by intro i j hij; omega)).elim
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  | succ r ih =>
    by_cases hs : s.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image (fun z => (s.filter (p z)).card) hs
    let t := s.filter (fun z => ¬ p x z)
    let u := s.filter (p x)
    have ht : TriFree p t r := by
      intro f hf hzero
      apply h (Fin.cons x f)
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hx
        | succ i => simpa using (mem_filter.mp (hf i)).1
      · intro i j hij
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero i hij).elim
        | succ j =>
          cases i using Fin.cases with
          | zero => simpa using (mem_filter.mp (hf j)).2
          | succ i => simpa using hzero i j (Fin.succ_lt_succ_iff.mp hij)
    have h₁ : u.card^2 ≤ ∑ z ∈ u, (s.filter (p z)).card := by
      rw [sq,← smul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun z hz => hmin z (mem_filter.mp hz).1
    have h₂ : ∑ z ∈ t, (t.filter (p z)).card ≤ ∑ z ∈ t, (s.filter (p z)).card :=
      Finset.sum_le_sum fun z _ => Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hu : u.card + t.card = s.card := Finset.card_filter_add_card_filter_not _
    calc
      s.card^2 = (u.card+t.card)^2 := by rw [hu]
      _ ≤ (r+1)*(u.card^2 + ∑ z ∈ t,(t.filter (p z)).card) := step_degree _ _ _ _ (ih t ht)
      _ ≤ _ := by
        rw [← Finset.sum_filter_add_sum_filter_not s (p x)]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)

theorem rank_bound {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (hf : Pairs S)
    (htri : ∀ {k : ℕ} (x y : Fin k → ZMod n),
      (∀ i, IsUnit (y i - x i)) → (∀ i j, i < j → ¬ IsUnit (y j - x i)) →
      k ≤ 2^n.primeFactors.card) :
    S.card^2 ≤ 2^n.primeFactors.card * (Edges S).card := by
  classical
  obtain ⟨f,hf⟩ := hf
  let p (a b : S) := IsUnit ((f b : ZMod n) - (a : ZMod n))
  have hh : TriFree p univ (2^n.primeFactors.card) := by
    intro v _ hz
    have h := htri (fun i => v i) (fun i => f (v i)) (fun i => hf (v i)) hz
    omega
  have hb := degree_bound _ _ _ hh
  rw [Finset.card_univ,Fintype.card_coe] at hb
  refine hb.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun x => (↑x.1,↑(f x.2)))
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_coe,mem_sigma,mem_filter] at h
    simp only [Edges,Finset.mem_coe,mem_filter,mem_product]
    exact ⟨⟨a.property,(f b).property⟩,h.2.2⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    have ha : a=c := Subtype.ext (congrArg Prod.fst h)
    have hb : b=d := f.injective (Subtype.ext (congrArg Prod.snd h))
    rw [ha,hb]

end SunCycle

namespace SunCycle
namespace TotientBound

open Finset

private def A (s : Finset ℕ) := ∏ p ∈ s, (p-1)^2
private def B (s : Finset ℕ) := ∏ p ∈ s, 2*p
private def R (s : Finset ℕ) := ∏ p ∈ s, p
private def slack (s : Finset ℕ) : ℕ := if 2 ∈ s then 1 else 2
private def primes : Finset ℕ := {2, 3, 5, 7, 11, 13}

private abbrev exceptional (n : ℕ) : Prop :=
    n=8 ∨ n=9 ∨ n=10 ∨ n=12 ∨ n=14 ∨ n=15 ∨ n=18 ∨ n=20 ∨ n=21 ∨ n=24 ∨
    n=30 ∨ n=36 ∨ n=42 ∨ n=60 ∨ n=66 ∨ n=78 ∨ n=84 ∨ n=90 ∨ n=210


variable {s : Finset ℕ}

private lemma A_factor {p : ℕ} (hp : p ∈ s) :
    A s = (p-1)^2 * A (s.erase p) :=
  (Finset.mul_prod_erase _ (fun i => (i-1)^2) hp).symm

private lemma B_factor {p : ℕ} (hp : p ∈ s) :
    B s = (2*p) * B (s.erase p) :=
  (Finset.mul_prod_erase _ (fun i => 2*i) hp).symm

private lemma A_pos (hs : ∀ p ∈ s, Nat.Prime p) : 0 < A s := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.sub_pos_of_lt (hs p hp).one_lt) _

/- Each factor from a prime greater than three is favorable. -/
private lemma large_part (hs : ∀ p ∈ s, 4 ≤ p) : B s ≤ A s := by
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have := hs p hp
  calc
    2*p ≤ 3*(p-1) := by omega
    _ ≤ (p-1)^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)

private lemma odd_part (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s) :
    2 * B s ≤ 3 * A s := by
  have h3 (p : ℕ) (hp : p ∈ s) : 3 ≤ p := by
    have hp2 : p ≠ 2 := by rintro rfl; contradiction
    have := (hs p hp).two_le
    omega
  by_cases he : 3 ∈ s
  · have hb : B (s.erase 3) ≤ A (s.erase 3) := by
      apply large_part
      intro p hp
      obtain ⟨hne, hp'⟩ := mem_erase.mp hp
      have := h3 p hp'
      omega
    rw [B_factor he, A_factor he]
    norm_num
    omega
  · have hb : B s ≤ A s := by
      apply large_part
      intro p hp
      have hn : p ≠ 3 := by rintro rfl; contradiction
      have := h3 p hp
      omega
    omega

private lemma six (hs : ∀ p ∈ s, Nat.Prime p) : slack s * B s ≤ 6 * A s := by
  unfold slack
  by_cases h : 2 ∈ s
  · have ho := odd_part (s:=s.erase 2) (fun p hp => hs p (mem_erase.mp hp).2)
      (notMem_erase _ _)
    rw [if_pos h, B_factor h, A_factor h]
    norm_num
    omega
  · rw [if_neg h]
    have := odd_part hs h
    omega

private lemma restrict_primes (hs : ∀ p ∈ s, Nat.Prime p) (he : A s ≤ slack s * B s) :
    s ⊆ primes := by
  intro p hp
  have bound : p < 15 := by
    by_contra! h
    have hs' : ∀ q ∈ s.erase p, Nat.Prime q :=
      fun q hq => hs q (mem_erase.mp hq).2
    have hs2 : slack s = slack (s.erase p) := by
      simp [slack, show 2 ≠ p by omega]
    rw [A_factor hp, B_factor hp, hs2, mul_left_comm] at he
    have hi := he.trans (Nat.mul_le_mul_left (2*p) (six hs'))
    rw [← mul_assoc] at hi
    have hu := Nat.le_of_mul_le_mul_right hi (A_pos hs')
    have hl := Nat.mul_le_mul_right (p-1) (show 14 ≤ p-1 by omega)
    rw [← sq] at hl
    omega
  have check : ∀ i : Fin 15, i.val.Prime → i.val ∈ primes := by decide
  exact check ⟨p,bound⟩ (hs p hp)


/- After the product bounds, only six potential prime divisors and
   a cofactor between one and six remain. -/
private lemma small_cases :
    ∀ s ∈ primes.powerset, ∀ d : Fin 7,
      7 ≤ d.val * R s → d.val * A s ≤ slack s * B s →
      exceptional (d.val * R s) := by
  decide +kernel


end TotientBound

open TotientBound

theorem exceptions (n : ℕ) (hn : 7 ≤ n)
    (h : n.totient^2 ≤ 2^n.primeFactors.card * (if 2 ∣ n then n else 2*n)) :
    n=8 ∨ n=9 ∨ n=10 ∨ n=12 ∨ n=14 ∨ n=15 ∨ n=18 ∨ n=20 ∨ n=21 ∨ n=24 ∨
    n=30 ∨ n=36 ∨ n=42 ∨ n=60 ∨ n=66 ∨ n=78 ∨ n=84 ∨ n=90 ∨ n=210 := by
  let s := n.primeFactors
  let d := n / R s
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hd : d * R s = n := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
  have hd0 : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h'
    rw [h', zero_mul] at hd
    omega
  have hφ : n.totient = d * ∏ p ∈ s, (p-1) := Nat.totient_eq_div_primeFactors_mul n
  have hφ2 : n.totient^2 = d*(d*A s) := by
    rw [hφ, mul_pow, sq d, mul_assoc, A, Finset.prod_pow]
  have hB : B s = 2^s.card * R s := by
    rw [B, R, Finset.prod_mul_distrib (f := fun _ : ℕ => (2:ℕ)) (g := fun i => i),
      Finset.prod_const]
  have hslack : (if 2 ∣ n then n else 2*n) = slack s * n := by
    have h2 : 2 ∈ s ↔ 2 ∣ n :=
      ⟨Nat.dvd_of_mem_primeFactors, fun h' => Nat.prime_two.mem_primeFactors h' (by omega)⟩
    by_cases hd2 : 2 ∣ n
    · rw [if_pos hd2, slack, if_pos (h2.mpr hd2), one_mul]
    · rw [if_neg hd2, slack, if_neg (mt h2.mp hd2)]
  have hi : d*A s ≤ slack s * B s := by
    apply Nat.le_of_mul_le_mul_left _ hd0
    calc
      _ = n.totient^2 := hφ2.symm
      _ ≤ 2^s.card * (slack s * n) := by rwa [← hslack]
      _ = d * (slack s * B s) := by
        rw [hB, ← hd]
        ring
  have hd6 := Nat.le_of_mul_le_mul_right (hi.trans (six hs)) (A_pos hs)
  have hp := restrict_primes hs ((Nat.le_mul_of_pos_left _ hd0).trans hi)
  change exceptional n
  rw [← hd]
  exact small_cases s (Finset.mem_powerset.mpr hp) ⟨d,by omega⟩ (by simpa only [hd]) hi

end SunCycle

namespace SunCycle

variable {F : Type*} [Field F] {n : ℕ}

def Cert (F : Type*) [Field F] (n : ℕ) (c : F) : Prop :=
  ∃ a b d w : F, IsPrimitiveRoot (a-c) n ∧ IsPrimitiveRoot (b-c) n ∧
    IsPrimitiveRoot (d-c) n ∧ IsPrimitiveRoot (w-c) n ∧ IsPrimitiveRoot (b/a) n ∧
    d ≠ a ∧ d ≠ b ∧ a*b=d*w

/-- A parametrization of the multiplicative group, used solely for existence. -/
abbrev Param (F : Type*) [Field F] (n : ℕ) := Multiplicative (ZMod n) ≃* Fˣ

variable (e : Param F n) (c : F)

def phase (z : ZMod n) : F := ↑(e (Multiplicative.ofAdd z))

lemma phase_inj : Function.Injective (phase e) := by
  intro a b h
  exact Multiplicative.ofAdd.injective (e.injective (Units.ext h))

lemma phase_ne (z : ZMod n) : phase e z ≠ 0 := Units.ne_zero _

lemma phase_surj {x : F} (hx : x ≠ 0) : ∃ z, phase e z = x := by
  refine ⟨(e.symm (Units.mk0 x hx)).toAdd,?_⟩
  simp [phase]

lemma phase_add (x y : ZMod n) : phase e (x+y) = phase e x * phase e y := by
  simp [phase]

lemma phase_sub (x y : ZMod n) : phase e (x-y) = phase e x / phase e y := by
  simp [phase]

variable [NeZero n]

lemma phase_root (z : ZMod n) : IsPrimitiveRoot (phase e z) n ↔ IsUnit z := by
  rw [phase,IsPrimitiveRoot.coe_units_iff,IsPrimitiveRoot.iff_orderOf,
    MulEquiv.orderOf_eq,orderOf_ofAdd_eq_addOrderOf]
  conv => lhs; lhs; arg 1; rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne n),Nat.div_eq_self,or_iff_right (NeZero.ne n),
    Nat.gcd_comm,← Nat.coprime_iff_gcd_eq_one,← ZMod.isUnit_iff_coprime,
    ZMod.natCast_zmod_val]

noncomputable def Allowed : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun z => IsPrimitiveRoot (phase e z-c) n

lemma allowed_iff {z : ZMod n} : z ∈ Allowed e c ↔ IsPrimitiveRoot (phase e z-c) n := by
  classical
  simp [Allowed]

lemma place (hn : 2<n) (hc : c^2=1) {γ : F} (hγ : IsPrimitiveRoot γ n) :
    ∃ z ∈ Allowed e c, phase e z=γ+c := by
  have h : γ+c ≠ 0 := by
    intro h0
    have hp : γ^2=1 := by rwa [eq_neg_of_add_eq_zero_left h0,neg_sq]
    have hd := Nat.le_of_dvd (by decide : 0<2) ((hγ.pow_eq_one_iff_dvd _).mp hp)
    omega
  obtain ⟨z,hz⟩ := phase_surj e h
  exact ⟨z,(allowed_iff _ _).mpr (by rwa [hz,add_sub_cancel_right]),hz⟩

lemma allowed_size [Fintype F] (hn : 2<n) (hc : c^2=1) (hF : Nat.card Fˣ = n) :
    n.totient ≤ (Allowed e c).card := by
  classical
  have hcard : Fintype.card Fˣ = n := by rwa [← Nat.card_eq_fintype_card]
  let U : Finset Fˣ := Finset.univ.filter fun a => orderOf a = n
  have hU : U.card = n.totient :=
    IsCyclic.card_orderOf_eq_totient (by rw [hcard] : n ∣ Fintype.card Fˣ)
  have hr (a : U) : IsPrimitiveRoot (a.val : F) n :=
    IsPrimitiveRoot.coe_units_iff.mpr
      (IsPrimitiveRoot.iff_orderOf.mpr (Finset.mem_filter.mp a.property).2)
  choose f hf he using fun a : U => place e c hn hc (hr a)
  rw [← hU]
  apply Finset.card_le_card_of_injective (f := fun a => ⟨f a,hf a⟩)
  intro a b h
  apply Subtype.ext
  apply Units.ext
  have hh : f a=f b := congrArg Subtype.val h
  exact add_right_cancel ((he a).symm.trans ((congrArg _ hh).trans (he b)))

lemma allowed_pairs (hn : 2<n) (hc : c^2=1)
    (hc' : ∀ γ : F, IsPrimitiveRoot γ n → IsPrimitiveRoot (c*γ) n) :
    Pairs (Allowed e c) := by
  have hr (a : Allowed e c) := (allowed_iff e c).mp a.property
  choose f hf he using fun a : Allowed e c => place e c hn hc (hr a).inv
  let g : Allowed e c → Allowed e c := fun a => ⟨f a,hf a⟩
  have hg : Function.Injective g := by
    intro a b h
    have hh : f a=f b := congrArg Subtype.val h
    have h' := (he a).symm.trans ((congrArg _ hh).trans (he b))
    exact Subtype.ext (phase_inj e (sub_left_inj.mp (inv_injective (add_right_cancel h'))))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_⟩
  intro a
  change IsUnit (f a-(a : ZMod n))
  rw [← phase_root e,phase_sub,he]
  have hp := phase_ne e a.val
  have hi := (hr a).ne_zero (NeZero.ne n)
  have hd : ((phase e a.val-c)⁻¹+c) / phase e a.val = c*(phase e a.val-c)⁻¹ := by
    rw [div_eq_iff hp]
    field_simp
    linear_combination -hc
  rw [hd]
  exact hc' _ (hr a).inv

lemma hit_of_cert (hn : 2<n) (hc : c^2=1) (h : Cert F n c) : Hit (Allowed e c) := by
  obtain ⟨a,b,d,w,ha,hb,hd,hw,hu,h1,h2,h3⟩ := h
  obtain ⟨x,hx,ex⟩ := place e c hn hc ha
  obtain ⟨y,hy,ey⟩ := place e c hn hc hb
  obtain ⟨z,hz,ez⟩ := place e c hn hc hd
  obtain ⟨v,hv,ev⟩ := place e c hn hc hw
  simp only [sub_add_cancel] at ex ey ez ev
  refine ⟨x,hx,y,hy,(phase_root e _).mp (by rwa [phase_sub,ey,ex]),z,hz,
    fun h => h1 (by rw [← ez,← ex,h]),fun h => h2 (by rw [← ez,← ey,h]),?_⟩
  have eh : x+y = z+v := phase_inj e (by rwa [phase_add,phase_add,ex,ey,ez,ev])
  rwa [eh,add_sub_cancel_left]

lemma transfer (h : Circular (Allowed e c)) :
    ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n, IsPrimitiveRoot
      ((a i : F)*(a ⟨(i.val+1)%n,Nat.mod_lt _ (NeZero.pos _)⟩ : F) - c) n := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.trans (Multiplicative.ofAdd.trans e.toEquiv), ?_⟩
  intro i
  have hh := (allowed_iff e c).mp (ha i)
  rw [phase_add] at hh
  exact hh

end SunCycle

namespace SunCycle

variable {n : ℕ} [NeZero n] {S : Finset (ZMod n)}

/-- A short cycle certificate can be checked by inspecting consecutive
entries of a list and reducing their sums modulo n. -/
lemma tour (t l : List ℕ)
    (ht : t.length=n ∧ t.Nodup ∧ (∀ i ∈ t, i<n) ∧
      (∀ x ∈ t.zip (t.rotate 1), (x.1+x.2)%n ∈ l))
    (hl : ∀ i ∈ l, (i : ZMod n) ∈ S) : Circular S := by
  obtain ⟨hlen,hnd,hlt,hc⟩ := ht
  let f (i : Fin n) := (t.get (i.cast hlen.symm) : ZMod n)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_,by simp [ZMod.card]⟩
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
    exact Fin.cast_injective _ (hnd.get_inj_iff.mp
      (h'.eq_of_lt_of_lt (hlt _ (List.get_mem _ _)) (hlt _ (List.get_mem _ _))))
  refine ⟨Equiv.ofBijective f hf,fun i => ?_⟩
  have hlt' : i.val < (t.zip (t.rotate 1)).length := by simp [hlen]
  have h := hl _ (hc _ (List.getElem_mem hlt'))
  simp only [List.getElem_zip,List.getElem_rotate,ZMod.natCast_mod,Nat.cast_add] at h
  change f i + f _ ∈ S
  simp only [f,List.get_eq_getElem,Fin.val_cast]
  simpa only [hlen] using h

lemma small_rescale (hc : ∀ U : Finset (ZMod n), n.totient ≤ U.card →
    (0 : ZMod n) ∈ U → (1 : ZMod n) ∈ U → Circular U)
    (hs : n.totient ≤ S.card) {x y t : ZMod n} (hx : x ∈ S) (hy : y ∈ S)
    (hd : IsUnit (y-x)) (ht : t+t=x) : Circular S := by
  classical
  let f (z : ZMod n) := x+(y-x)*z
  have hf : Function.Injective f := fun _ _ h => hd.mul_left_cancel (add_left_cancel h)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let U := S.image e.symm
  have hu : n.totient ≤ U.card := by rwa [Finset.card_image_of_injective S e.symm.injective]
  have hm (z : ZMod n) : z ∈ U ↔ f z ∈ S := by
    change z ∈ S.image e.symm ↔ e z ∈ S
    simp [Finset.mem_image,Equiv.symm_apply_eq]
  obtain ⟨a,ha⟩ := hc U hu ((hm 0).mpr (by simpa [f] using hx))
    ((hm 1).mpr (by simpa [f] using hy))
  apply affine hd t a
  intro i
  rw [ht]
  exact (hm _).mp (ha i)

lemma small_case (hc : ∀ U : Finset (ZMod n), n.totient ≤ U.card →
    (0 : ZMod n) ∈ U → (1 : ZMod n) ∈ U → Circular U)
    (hs : n.totient ≤ S.card) (hp : Pairs S) : Circular S := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ((Nat.totient_pos.mpr (NeZero.pos n)).trans_le hs)
  let y := f ⟨x,hx⟩
  have hd : IsUnit (y.val-x) := hf _
  rcases orient x y.val with ⟨t,ht⟩|⟨t,ht⟩|he
  · exact small_rescale hc hs hx y.property hd ht
  · exact small_rescale hc hs y.property hx (by simpa using hd.neg) ht
  · exact (he hd).elim

end SunCycle

namespace SunCycle
variable {n : ℕ} [NeZero n] {S : Finset (ZMod n)} {k l : ℕ}

lemma tour3 (t : List ℕ) (h0 : (0 : ZMod n) ∈ S) (h1 : (1 : ZMod n) ∈ S)
    (hk : (k : ZMod n) ∈ S)
    (ht : t.length=n ∧ t.Nodup ∧ (∀ i ∈ t, i<n) ∧
      (∀ x ∈ t.zip (t.rotate 1), (x.1+x.2)%n ∈ [0,1,k])) : Circular S := by
  refine tour t [0,1,k] ht ?_
  simp [h0,h1,hk]

lemma tour4 (t : List ℕ) (h0 : (0 : ZMod n) ∈ S) (h1 : (1 : ZMod n) ∈ S)
    (hk : (k : ZMod n) ∈ S) (hl : (l : ZMod n) ∈ S)
    (ht : t.length=n ∧ t.Nodup ∧ (∀ i ∈ t, i<n) ∧
      (∀ x ∈ t.zip (t.rotate 1), (x.1+x.2)%n ∈ [0,1,k,l])) : Circular S := by
  refine tour t [0,1,k,l] ht ?_
  simp [h0,h1,hk,hl]
end SunCycle

namespace SunCycle

lemma case8 (S : Finset (ZMod 8)) (hsize : Nat.totient 8 ≤ S.card)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) : Circular S := by
  let u := S.image ZMod.val
  have hu : 4 ≤ u.card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]
    exact le_trans (by decide : 4 ≤ Nat.totient 8) hsize
  have lt (k : ℕ) (hk : k ∈ u) : k < 8 := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hk
    exact r.val_lt
  have mem (k : ℕ) (hk : k ∈ u) : (k : ZMod 8) ∈ S := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    rwa [ZMod.natCast_zmod_val]
  by_contra hh
  have hsub : u ⊆ {0,1,5} := by
    intro k hk
    have hl := lt k hk
    by_contra he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    have hw : k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=7 := by omega
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · have h2 : 2 ∈ u := hk
      exact hh (tour3 [0,1,7,3,5,4,6,2] h0 h1 (mem 2 h2) (by decide +kernel))
    · have h3 : 3 ∈ u := hk
      exact hh (tour3 [0,1,2,7,4,5,6,3] h0 h1 (mem 3 h3) (by decide +kernel))
    · have h4 : 4 ∈ u := hk
      exact hh (tour3 [0,1,7,2,6,3,5,4] h0 h1 (mem 4 h4) (by decide +kernel))
    · have h6 : 6 ∈ u := hk
      exact hh (tour3 [0,1,7,2,4,5,3,6] h0 h1 (mem 6 h6) (by decide +kernel))
    · have h7 : 7 ∈ u := hk
      exact hh (tour3 [0,1,6,3,4,5,2,7] h0 h1 (mem 7 h7) (by decide +kernel))
  exact (by decide : ¬ 4 ≤ ({0,1,5} : Finset ℕ).card) (hu.trans (Finset.card_le_card hsub))

lemma case10 (S : Finset (ZMod 10)) (hsize : Nat.totient 10 ≤ S.card)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) : Circular S := by
  let u := S.image ZMod.val
  have hu : 4 ≤ u.card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]
    exact le_trans (by decide : 4 ≤ Nat.totient 10) hsize
  have lt (k : ℕ) (hk : k ∈ u) : k < 10 := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hk
    exact r.val_lt
  have mem (k : ℕ) (hk : k ∈ u) : (k : ZMod 10) ∈ S := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    rwa [ZMod.natCast_zmod_val]
  by_contra hh
  have hsub : u ⊆ {0,1,4,6,8} := by
    intro k hk
    have hl := lt k hk
    by_contra he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    have hw : k=2 ∨ k=3 ∨ k=5 ∨ k=7 ∨ k=9 := by omega
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · have h2 : 2 ∈ u := hk
      exact hh (tour3 [0,1,9,3,7,5,6,4,8,2] h0 h1 (mem 2 h2) (by decide +kernel))
    · have h3 : 3 ∈ u := hk
      exact hh (tour3 [0,1,9,2,8,5,6,4,7,3] h0 h1 (mem 3 h3) (by decide +kernel))
    · have h5 : 5 ∈ u := hk
      exact hh (tour3 [0,1,9,2,8,3,7,4,6,5] h0 h1 (mem 5 h5) (by decide +kernel))
    · have h7 : 7 ∈ u := hk
      exact hh (tour3 [0,1,9,8,2,5,6,4,3,7] h0 h1 (mem 7 h7) (by decide +kernel))
    · have h9 : 9 ∈ u := hk
      exact hh (tour3 [0,1,8,3,6,5,4,7,2,9] h0 h1 (mem 9 h9) (by decide +kernel))
  have ab : (4 ∈ u ∧ 6 ∈ u) ∨ (4 ∈ u ∧ 8 ∈ u) ∨ (6 ∈ u ∧ 8 ∈ u) := by
    by_contra! h
    by_cases h4 : 4 ∈ u
    · have hh : u ⊆ {0,1,4} := by
        intro j hj
        have := hsub hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢
        rcases this with rfl|rfl|rfl|rfl|rfl <;> tauto
      exact (by decide : ¬ 4 ≤ ({0,1,4} : Finset ℕ).card) (hu.trans (Finset.card_le_card hh))
    by_cases h6 : 6 ∈ u
    · have hh : u ⊆ {0,1,6} := by
        intro j hj
        have := hsub hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢
        rcases this with rfl|rfl|rfl|rfl|rfl <;> tauto
      exact (by decide : ¬ 4 ≤ ({0,1,6} : Finset ℕ).card) (hu.trans (Finset.card_le_card hh))
    by_cases h8 : 8 ∈ u
    · have hh : u ⊆ {0,1,8} := by
        intro j hj
        have := hsub hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢
        rcases this with rfl|rfl|rfl|rfl|rfl <;> tauto
      exact (by decide : ¬ 4 ≤ ({0,1,8} : Finset ℕ).card) (hu.trans (Finset.card_le_card hh))
    have hf : u ⊆ {0,1} := by
      intro j hj
      have := hsub hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢
      rcases this with rfl|rfl|rfl|rfl|rfl <;> tauto
    exact (by decide : ¬ 4 ≤ ({0,1} : Finset ℕ).card) (hu.trans (Finset.card_le_card hf))
  rcases ab with ⟨h4,h6⟩|⟨h4,h8⟩|⟨h6,h8⟩
  ·
    exact hh (tour4 [0,1,3,7,9,5,6,8,2,4] h0 h1 (mem 4 h4) (mem 6 h6) (by decide +kernel))
  ·
    exact hh (tour4 [0,1,9,2,8,6,5,3,7,4] h0 h1 (mem 4 h4) (mem 8 h8) (by decide +kernel))
  ·
    exact hh (tour4 [0,1,9,7,3,5,6,4,2,8] h0 h1 (mem 6 h6) (mem 8 h8) (by decide +kernel))

lemma case12 (S : Finset (ZMod 12)) (hsize : Nat.totient 12 ≤ S.card)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) : Circular S := by
  let u := S.image ZMod.val
  have hu : 4 ≤ u.card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]
    exact le_trans (by decide : 4 ≤ Nat.totient 12) hsize
  have lt (k : ℕ) (hk : k ∈ u) : k < 12 := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hk
    exact r.val_lt
  have mem (k : ℕ) (hk : k ∈ u) : (k : ZMod 12) ∈ S := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    rwa [ZMod.natCast_zmod_val]
  by_contra hh
  have hsub : u ⊆ {0,1,7,8} := by
    intro k hk
    have hl := lt k hk
    by_contra he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    have hw : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have h2 : 2 ∈ u := hk
      exact hh (tour3 [0,1,11,3,9,5,7,6,8,4,10,2] h0 h1 (mem 2 h2) (by decide +kernel))
    · have h3 : 3 ∈ u := hk
      exact hh (tour3 [0,1,2,11,4,9,6,7,8,5,10,3] h0 h1 (mem 3 h3) (by decide +kernel))
    · have h4 : 4 ∈ u := hk
      exact hh (tour3 [0,1,3,9,7,6,10,2,11,5,8,4] h0 h1 (mem 4 h4) (by decide +kernel))
    · have h5 : 5 ∈ u := hk
      exact hh (tour3 [0,1,11,6,7,10,2,3,9,4,8,5] h0 h1 (mem 5 h5) (by decide +kernel))
    · have h6 : 6 ∈ u := hk
      exact hh (tour3 [0,1,11,2,10,3,9,4,8,5,7,6] h0 h1 (mem 6 h6) (by decide +kernel))
    · have h9 : 9 ∈ u := hk
      exact hh (tour3 [0,1,11,2,10,3,6,7,5,8,4,9] h0 h1 (mem 9 h9) (by decide +kernel))
    · have h10 : 10 ∈ u := hk
      exact hh (tour3 [0,1,11,2,8,5,7,6,4,9,3,10] h0 h1 (mem 10 h10) (by decide +kernel))
    · have h11 : 11 ∈ u := hk
      exact hh (tour3 [0,1,10,3,8,5,6,7,4,9,2,11] h0 h1 (mem 11 h11) (by decide +kernel))
  have eq : u = {0,1,7,8} := Finset.eq_of_subset_of_card_le hsub
    (le_trans (by decide : ({0,1,7,8} : Finset ℕ).card ≤ 4) hu)
  have h7 : 7 ∈ u := by rw [eq]; decide
  have h8 : 8 ∈ u := by rw [eq]; decide
  exact hh (tour4 [0,1,11,2,6,7,5,3,10,9,4,8] h0 h1 (mem 7 h7) (mem 8 h8) (by decide +kernel))

lemma case15 (S : Finset (ZMod 15)) (hsize : Nat.totient 15 ≤ S.card)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) : Circular S := by
  let u := S.image ZMod.val
  have hu : 8 ≤ u.card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]
    exact le_trans (by decide : 8 ≤ Nat.totient 15) hsize
  have lt (k : ℕ) (hk : k ∈ u) : k < 15 := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hk
    exact r.val_lt
  have mem (k : ℕ) (hk : k ∈ u) : (k : ZMod 15) ∈ S := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    rwa [ZMod.natCast_zmod_val]
  by_contra hh
  have hsub : u ⊆ {0,1,3,4,7,9,12,13} := by
    intro k hk
    have hl := lt k hk
    by_contra he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    have hw : k=2 ∨ k=5 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=11 ∨ k=14 := by omega
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have h2 : 2 ∈ u := hk
      exact hh (tour3 [0,1,14,3,12,5,10,7,8,9,6,11,4,13,2] h0 h1 (mem 2 h2) (by decide +kernel))
    · have h5 : 5 ∈ u := hk
      exact hh (tour3 [0,1,14,2,3,13,7,8,12,4,11,9,6,10,5] h0 h1 (mem 5 h5) (by decide +kernel))
    · have h6 : 6 ∈ u := hk
      exact hh (tour3 [0,1,5,10,11,4,2,14,7,8,13,3,12,9,6] h0 h1 (mem 6 h6) (by decide +kernel))
    · have h8 : 8 ∈ u := hk
      exact hh (tour3 [0,1,14,2,13,3,12,4,11,5,10,6,9,7,8] h0 h1 (mem 8 h8) (by decide +kernel))
    · have h10 : 10 ∈ u := hk
      exact hh (tour3 [0,1,9,6,4,12,13,3,7,8,2,14,11,5,10] h0 h1 (mem 10 h10) (by decide +kernel))
    · have h11 : 11 ∈ u := hk
      exact hh (tour3 [0,1,14,12,4,7,8,3,13,2,9,6,10,5,11] h0 h1 (mem 11 h11) (by decide +kernel))
    · have h14 : 14 ∈ u := hk
      exact hh (tour3 [0,1,13,3,11,5,9,7,8,6,10,4,12,2,14] h0 h1 (mem 14 h14) (by decide +kernel))
  have eq : u = {0,1,3,4,7,9,12,13} := Finset.eq_of_subset_of_card_le hsub
    (le_trans (by decide : ({0,1,3,4,7,9,12,13} : Finset ℕ).card ≤ 8) hu)
  have h3 : 3 ∈ u := by rw [eq]; decide
  have h4 : 4 ∈ u := by rw [eq]; decide
  exact hh (tour4 [0,1,14,2,13,3,12,6,9,7,8,10,5,11,4] h0 h1 (mem 3 h3) (mem 4 h4) (by decide +kernel))

lemma case24 (S : Finset (ZMod 24)) (hsize : Nat.totient 24 ≤ S.card)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) : Circular S := by
  let u := S.image ZMod.val
  have hu : 8 ≤ u.card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]
    exact le_trans (by decide : 8 ≤ Nat.totient 24) hsize
  have lt (k : ℕ) (hk : k ∈ u) : k < 24 := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hk
    exact r.val_lt
  have mem (k : ℕ) (hk : k ∈ u) : (k : ZMod 24) ∈ S := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    rwa [ZMod.natCast_zmod_val]
  by_contra hh
  have hsub : u ⊆ {0,1,7,13,19} := by
    intro k hk
    have hl := lt k hk
    by_contra he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    have hw : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have h2 : 2 ∈ u := hk
      exact hh (tour3 [0,1,23,3,21,5,19,7,17,9,15,11,13,12,14,10,16,8,18,6,20,4,22,2] h0 h1 (mem 2 h2) (by decide +kernel))
    · have h3 : 3 ∈ u := hk
      exact hh (tour3 [0,1,2,23,4,21,6,19,8,17,10,15,12,13,14,11,16,9,18,7,20,5,22,3] h0 h1 (mem 3 h3) (by decide +kernel))
    · have h4 : 4 ∈ u := hk
      exact hh (tour3 [0,1,3,21,7,17,11,14,10,18,6,22,2,23,5,19,9,15,13,12,16,8,20,4] h0 h1 (mem 4 h4) (by decide +kernel))
    · have h5 : 5 ∈ u := hk
      exact hh (tour3 [0,1,23,2,3,22,7,17,12,13,11,18,6,19,10,14,15,9,16,8,21,4,20,5] h0 h1 (mem 5 h5) (by decide +kernel))
    · have h6 : 6 ∈ u := hk
      exact hh (tour3 [0,1,23,2,4,21,3,22,8,17,7,18,12,13,11,14,16,9,15,10,20,5,19,6] h0 h1 (mem 6 h6) (by decide +kernel))
    · have h8 : 8 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,10,14,11,13,12,20,4,21,3,5,19,6,18,7,17,15,9,16,8] h0 h1 (mem 8 h8) (by decide +kernel))
    · have h9 : 9 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,3,6,19,5,20,4,21,12,13,11,14,10,15,18,7,17,8,16,9] h0 h1 (mem 9 h9) (by decide +kernel))
    · have h10 : 10 ∈ u := hk
      exact hh (tour3 [0,1,23,11,13,12,22,2,8,17,7,3,21,4,6,18,16,9,15,19,5,20,14,10] h0 h1 (mem 10 h10) (by decide +kernel))
    · have h11 : 11 ∈ u := hk
      exact hh (tour3 [0,1,23,12,13,22,2,9,16,8,3,21,4,7,17,18,6,19,5,20,15,10,14,11] h0 h1 (mem 11 h11) (by decide +kernel))
    · have h12 : 12 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,3,21,4,20,5,19,6,18,7,17,8,16,9,15,10,14,11,13,12] h0 h1 (mem 12 h12) (by decide +kernel))
    · have h14 : 14 ∈ u := hk
      exact hh (tour3 [0,1,23,15,9,5,19,6,8,16,22,2,12,13,11,3,21,17,7,18,20,4,10,14] h0 h1 (mem 14 h14) (by decide +kernel))
    · have h15 : 15 ∈ u := hk
      exact hh (tour3 [0,1,14,11,4,21,18,7,8,17,22,3,12,13,2,23,16,9,6,19,20,5,10,15] h0 h1 (mem 15 h15) (by decide +kernel))
    · have h16 : 16 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,18,6,19,21,3,13,12,4,20,5,11,14,10,15,9,7,17,8,16] h0 h1 (mem 16 h16) (by decide +kernel))
    · have h17 : 17 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,19,5,12,13,4,20,21,3,14,11,6,18,7,10,15,9,16,8,17] h0 h1 (mem 17 h17) (by decide +kernel))
    · have h18 : 18 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,3,21,4,20,5,19,6,12,13,11,14,10,15,9,16,8,17,7,18] h0 h1 (mem 18 h18) (by decide +kernel))
    · have h20 : 20 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,3,21,4,16,9,15,10,14,11,13,12,8,17,7,18,6,19,5,20] h0 h1 (mem 20 h20) (by decide +kernel))
    · have h21 : 21 ∈ u := hk
      exact hh (tour3 [0,1,23,2,22,3,18,7,17,8,16,9,12,13,11,14,10,15,6,19,5,20,4,21] h0 h1 (mem 21 h21) (by decide +kernel))
    · have h22 : 22 ∈ u := hk
      exact hh (tour3 [0,1,23,2,20,5,19,6,16,9,15,10,12,13,11,14,8,17,7,18,4,21,3,22] h0 h1 (mem 22 h22) (by decide +kernel))
    · have h23 : 23 ∈ u := hk
      exact hh (tour3 [0,1,22,3,20,5,18,7,16,9,14,11,12,13,10,15,8,17,6,19,4,21,2,23] h0 h1 (mem 23 h23) (by decide +kernel))
  exact (by decide : ¬ 8 ≤ ({0,1,7,13,19} : Finset ℕ).card) (hu.trans (Finset.card_le_card hsub))

end SunCycle

namespace SunCycle

/-- The large cases follow from the triangular bound. For the remaining
field orders we use either a short universal cycle or an explicit witness. -/
theorem cyclic {n : ℕ} [NeZero n] (hn : 7 ≤ n) (hq : IsPrimePow (n+1))
    (S : Finset (ZMod n)) (hp : Pairs S) (hs : n.totient ≤ S.card)
    (hprime : n=18 ∨ n=30 ∨ n=36 ∨ n=42 ∨ n=60 ∨ n=66 ∨ n=78 ∨ n=210 → Hit S) :
    Circular S := by
  by_cases hh : Hit S
  · exact hh.circular
  have h := no_hit_bound hh
  have he := exceptions n hn ((Nat.pow_le_pow_left hs 2).trans
    ((rank_bound S hp tri_bound).trans (Nat.mul_le_mul_left _ h)))
  have hnp := mt hprime hh
  have hn' : n=8 ∨ n=10 ∨ n=12 ∨ n=15 ∨ n=24 := by
    have hbad : n ≠ 9 ∧ n ≠ 14 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 84 ∧ n ≠ 90 := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro hne <;> subst n <;>
        exact (by decide +kernel : ¬ IsPrimePow (_+1)) hq
    omega
  rcases hn' with rfl|rfl|rfl|rfl|rfl
  · exact small_case case8 hs hp
  · exact small_case case10 hs hp
  · exact small_case case12 hs hp
  · exact small_case case15 hs hp
  · exact small_case case24 hs hp

theorem shifted (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7)
    (c : F) (hc : c^2=1)
    (hc' : ∀ γ : F, IsPrimitiveRoot γ (Fintype.card F-1) →
      IsPrimitiveRoot (c*γ) (Fintype.card F-1))
    (hp : ∀ n : ℕ, Fintype.card F = n+1 →
      n=18 ∨ n=30 ∨ n=36 ∨ n=42 ∨ n=60 ∨ n=66 ∨ n=78 ∨ n=210 → Cert F n c) :
    let m := Fintype.card F - 1
    ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m, IsPrimitiveRoot
      ((a i : F)*(a ⟨(i.val+1)%m,Nat.mod_lt _ (by omega)⟩ : F) - c) m := by
  let n := Fintype.card F - 1
  have hn : 7 ≤ n := by unfold n; omega
  have hq : Fintype.card F = n+1 := by unfold n; omega
  have hu : Nat.card Fˣ = n := by rw [Nat.card_units,Nat.card_eq_fintype_card]
  let : NeZero n := ⟨by omega⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let e : Param F n := zmodMulEquivOfGenerator hg hu
  have hpq := FiniteField.isPrimePow_card F
  rw [hq] at hpq
  apply transfer e c
  exact cyclic hn hpq _ (allowed_pairs e c (by omega) hc hc')
    (allowed_size e c (by omega) hc hu) (fun h => hit_of_cert e c (by omega) hc (hp n hq h))

end SunCycle
namespace SunCycle

/-- A finite test for exact multiplicative order, using the prime divisors of n. -/
private abbrev root_ok {q : ℕ} (n : ℕ) (x : ZMod q) : Prop :=
  x ^ n = 1 ∧ ∀ p ∈ n.primeFactors, x ^ (n/p) ≠ 1

private theorem prime_case {n q : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : q.Prime) (h : Fintype.card F = q) (hn : 0 < n)
    (c a b d w u : ZMod q)
    (hx : root_ok n (a-c) ∧ root_ok n (b-c) ∧ root_ok n (d-c) ∧ root_ok n (w-c) ∧
      root_ok n u ∧ a ≠ 0 ∧ u*a = b ∧ d ≠ a ∧ d ≠ b ∧ a*b = d*w) :
    Cert F n (ZMod.ringEquivOfPrime F hp h c) := by
  let e := ZMod.ringEquivOfPrime F hp h
  have step {x : ZMod q} (hr : root_ok n x) : IsPrimitiveRoot (e x) n := by
    apply IsPrimitiveRoot.map_of_injective _ e.injective
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact orderOf_eq_of_pow_and_pow_div_prime hn hr.1
      (fun p hpr hd => hr.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hd, hn.ne'⟩))
  obtain ⟨ha, hb, hd, hw, hu, ha0, hub, hda, hdb, hprod⟩ := hx
  have ha' : e a ≠ 0 := by simpa only [map_zero] using e.injective.ne ha0
  refine ⟨e a, e b, e d, e w, ?_, ?_, ?_, ?_, ?_, e.injective.ne hda,
    e.injective.ne hdb, ?_⟩
  · simpa only [map_sub] using step ha
  · simpa only [map_sub] using step hb
  · simpa only [map_sub] using step hd
  · simpa only [map_sub] using step hw
  · rw [← hub, map_mul, mul_div_cancel_right₀ _ ha']
    exact step hu
  · rw [← map_mul, ← map_mul, hprod]

theorem prime_cert {n : ℕ} (F : Type*) [Field F] [Fintype F] (h : Fintype.card F = n+1)
    (hn : n=18 ∨ n=30 ∨ n=36 ∨ n=42 ∨ n=60 ∨ n=66 ∨ n=78 ∨ n=210) :
    Cert F n 1 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [map_one] using
      prime_case (n := 18) (q := 19) (by decide +kernel) h (by decide)
        1 16 15 3 4 14 (by decide +kernel)
  · simpa only [map_one] using
      prime_case (n := 30) (q := 31) (by decide +kernel) h (by decide)
        1 4 12 18 13 3 (by decide +kernel)
  · simpa only [map_one] using
      prime_case (n := 36) (q := 37) (by decide +kernel) h (by decide)
        1 18 21 16 19 32 (by decide +kernel)
  · simpa only [map_one] using
      prime_case (n := 42) (q := 43) (by decide +kernel) h (by decide)
        1 21 20 4 19 3 (by decide +kernel)
  · simpa only [map_one] using
      prime_case (n := 60) (q := 61) (by decide +kernel) h (by decide)
        1 3 18 36 32 6 (by decide +kernel)
  · simpa only [map_one] using
      prime_case (n := 66) (q := 67) (by decide +kernel) h (by decide)
        1 14 12 21 8 20 (by decide +kernel)
  · simpa only [map_one] using
      prime_case (n := 78) (q := 79) (by decide +kernel) h (by decide)
        1 4 35 30 31 68 (by decide +kernel)
  · simpa only [map_one] using
      prime_case (n := 210) (q := 211) (by decide +kernel) h (by decide)
        1 23 49 4 18 48 (by decide +kernel)

end SunCycle

namespace OpenProblemsAttempt

theorem solution (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7) :
    let m := Fintype.card F - 1
    ∃ a : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((a i : F) * (a ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : F) - 1) m := by
  exact SunCycle.shifted F hF 1 (one_pow _) (by simp) (fun _ h => SunCycle.prime_cert F h)

end OpenProblemsAttempt
