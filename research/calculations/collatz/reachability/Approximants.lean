import Lower

/-! Cutoff errors and natural densities for unrestricted ancestor searches. -/

section Transfer

/-
# A uniform cutoff for visits from exceptional roots

The horizon J separates slowly descending prefixes from all others.
Once the roots are sparse, a second advance controls every value ever
visited by their whole trajectories.
-/
open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def denseTail (N J a : ℕ) :=
  (range N).filter (fun m ↦ 2^J < 2*3^(odds J m+a))

lemma heavy {N J a m : ℕ} (hm : m ∈ denseTail N J a) :
    tilt^J ≤ (12/7:ℚ)^(a+1)*w J m := by
  have hh := cutoff _ _ (mem_filter.mp hm).2
  rw [w,← pow_add,add_comm (a+1),← add_assoc]
  apply (pow_le_pow_iff_left₀ (pow_nonneg tilt_pos.le _) (by positivity) (by decide : 485 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm J,mul_comm _ 485,pow_mul tilt]
  apply (pow_le_pow_left₀ (pow_nonneg tilt_pos.le _) tilt_upper J).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hh

lemma dense_bound (N J a : ℕ) :
    ((denseTail N J a).card:ℚ) ≤
      2*(12/7:ℚ)^a * ((N:ℚ)+2^J) * (85/88:ℚ)^J := by
  let r := N/2^J+1
  have hu : N ≤ r*2^J :=
    ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^J)).mp (show N/2^J < r by
      exact Nat.lt_succ_self _)).le
  have hl : r*2^J ≤ N+2^J := by
    unfold r;rw [Nat.succ_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hs : denseTail N J a ⊆ range (r*2^J) :=
    fun _ hm ↦ mem_range.mpr ((mem_range.mp (mem_filter.mp hm).1).trans_le hu)
  apply le_of_mul_le_mul_right _ (pow_pos tilt_pos J)
  calc
    _ = ∑ _ ∈ denseTail N J a, tilt^J := by simp
    _ ≤ ∑ m ∈ denseTail N J a, (12/7:ℚ)^(a+1)*w J m :=
      sum_le_sum (fun _ hm ↦ heavy hm)
    _ ≤ ∑ m ∈ range (r*2^J), (12/7:ℚ)^(a+1)*w J m :=
      sum_le_sum_of_subset_of_nonneg hs (fun m _ _ ↦ mul_nonneg (by positivity) (w_nonneg _ _))
    _ = (12/7:ℚ)*(12/7:ℚ)^a * (r*2^J) * ((85/88:ℚ)^J * tilt^J) := by
      rw [← mul_sum,weight_blocks,pow_succ',← mul_pow,
        show (85/88:ℚ)*tilt=(19/7:ℚ)/2 by norm_num [rate,tilt],div_pow (19/7:ℚ) 2 J]
      field_simp
    _ ≤ _ := by
      rw [mul_assoc _ ((85/88:ℚ)^J) (tilt^J)]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (pow_nonneg tilt_pos.le _))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (by exact_mod_cast hl) (by positivity) (by positivity)

/-- Advance sparse exceptional roots an additional J steps at the target
scale. The points failing to drop are charged by the same parity mass. -/
lemma transfer_count {N J a : ℕ} (hn : 2^(a+J) ≤ N) (R : Finset ℕ) :
    (visited R N).card ≤ N/2^a+1 + R.card*J + (denseTail N J a).card := by
  let B := N / 2^a + 1
  have hN : N < 2^a*B := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hj : 2^J ≤ B := by
    rw [pow_add,mul_comm] at hn
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hn |>.trans (Nat.le_succ _)
  let S := visited R N \ denseTail N J a
  have hs (n) (h : n ∈ S) : ∃ m ∈ R, ∃ j : ℕ, T^[j] m = n :=
    (mem_visited.mp (mem_sdiff.mp h).1).2
  have sub : S.image (T^[J]) ⊆ range B := by
    intro y hy
    obtain ⟨n,h,rfl⟩ := mem_image.mp hy
    obtain ⟨hv,ht⟩ := mem_sdiff.mp h
    have hm := (mem_visited.mp hv).1
    apply mem_range.mpr
    by_contra! hb
    refine ht (mem_filter.mpr ⟨mem_range.mpr hm,?_⟩)
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    refine lt_of_le_of_lt ((Nat.mul_le_mul_left _ hb).trans (upper _ _)) ?_
    have hp : B ≤ 2^a*B := Nat.le_mul_of_pos_left _ (by positivity)
    have hg : 2^a ≤ 3^a := Nat.pow_le_pow_left (by decide) _
    have hh := Nat.mul_le_mul_right B hg
    rw [pow_add,show 2*(3^(odds J n)*3^a)*B=3^(odds J n)*(2*(3^a*B)) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hu := card_le_card sub
  rw [card_range] at hu
  apply card_le_card_sdiff_add_card.trans
  exact Nat.add_le_add_right ((union_loss R S hs _).trans (Nat.add_le_add_right hu _)) _

lemma dense_small {N a s u : ℕ} (hs : s+u ≤ 2*a) (hN : 2^(64*a) ≤ N) :
    (denseTail N (64*a) u).card * 2^s ≤ 4*N := by
  have hN' : (N:ℚ)+2^(64*a) ≤ 2*N := by
    have : (2:ℚ)^(64*a) ≤ N := by exact_mod_cast hN
    linarith
  have hp : (12/7:ℚ)^u * 2^s ≤ 4^a := by
    calc
      _ ≤ (2:ℚ)^u * 2^s :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      _ ≤ (2:ℚ)^(2*a) := by
        rw [← pow_add,add_comm u]
        exact pow_le_pow_right₀ (by norm_num) hs
      _ = _ := by rw [pow_mul]; norm_num
  have hr : (4:ℚ)^a * (85/88:ℚ)^(64*a) ≤ 1 := by
    rw [pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hm : ((denseTail N (64*a) u).card:ℚ) * 2^s ≤ 4*N := by
    calc
      _ ≤ (2*(12/7)^u * ((N:ℚ)+2^(64*a)) * (85/88)^(64*a))*2^s :=
        mul_le_mul_of_nonneg_right (dense_bound N _ _) (by positivity)
      _ = 2*((N:ℚ)+2^(64*a))*(((12/7)^u*2^s)*(85/88)^(64*a)) := by ring
      _ ≤ 2*(2*(N:ℚ))*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN' (by norm_num))
          ((mul_le_mul_of_nonneg_right hp (by positivity)).trans hr) (by positivity) (by positivity)
      _ = _ := by ring
  exact_mod_cast hm

theorem transfer_small {N a : ℕ} (hN : 2^(a+64*a) ≤ N) :
    (visited (denseTail N (64*a) 0) N).card * 2^a ≤ 262*N := by
  let R := denseTail N (64*a) 0
  have hj : 2^(64*a) ≤ N := (Nat.pow_le_pow_right (by decide) (by omega :
    64*a ≤ a+64*a)).trans hN
  have hr : R.card * 2^(a+a) ≤ 4*N := dense_small (by omega) hj
  have hu := dense_small (show a+a ≤ 2*a by omega) hj
  have hp : 2^a ≤ N := (Nat.pow_le_pow_right (by decide) (by omega :
    a ≤ a+64*a)).trans hN
  have hh : R.card*(64*a)*2^a ≤ 64*(4*N) := by
    calc
      _ = 64 * (R.card * (a * 2^a)) := by ring
      _ ≤ 64 * (R.card * (2^a*2^a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))
      _ ≤ _ := by rw [← pow_add]; exact Nat.mul_le_mul_left _ hr
  apply (Nat.mul_le_mul_right _ (transfer_count hN R)).trans
  rw [add_mul,add_mul,add_mul,one_mul]
  have := Nat.div_mul_le_self N (2^a)
  omega

/-- At a shortcut state z, allow the optional intermediate ordinary value
3z+1 when the flag b records the ordinary map. -/
def presents (b : Bool) (z y : ℕ) : Prop := z=y ∨ (b=true ∧ ¬Even z ∧ 3*z+1=y)

def access (b : Bool) (h y : ℕ) : Prop :=
  ∃ m j : ℕ, 2^h*m < y ∧ presents b (T^[j] m) y

def accessBy (b : Bool) (h J y : ℕ) : Prop :=
  ∃ m j : ℕ, j ≤ J ∧ 2^h*m < y ∧ presents b (T^[j] m) y

def upto (P : ℕ → Prop) (N : ℕ) := (range N).filter P

lemma by_subset (b : Bool) (h J N : ℕ) :
    upto (accessBy b h J) N ⊆ upto (access b h) N := by
  intro y hy
  obtain ⟨hy,m,j,_,he,hb⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,m,j,he,hb⟩

lemma long_access {b : Bool} {h J N y : ℕ} (hJ : 0 < J) (hy : y < N) (hL : 2^(h+J) ≤ y)
    (ha : access b h y) (hn : ¬accessBy b h J y) :
    y ∈ visited (denseTail N J 0) N ∨
      y ∈ (visited (denseTail N J 0) N).image (fun z ↦ 3*z+1) := by
  obtain ⟨m,j,hm,hj⟩ := ha
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hL
  have hl := last_merge ((below_iff hp).mp hm) (show T^[j] m = T^[j] m from rfl)
  obtain ⟨x,k,hx,he,hrest⟩ := hl
  have hs := (below_iff hp).mpr hx
  have hk : J < k := lt_of_not_ge fun h ↦ hn ⟨x,k,h,hs,by rw [he];exact hj⟩
  have hx' : y ≤ 2^h*T^[J] x :=
    le_of_not_gt fun h ↦ (hrest _ hJ hk.le).not_gt ((below_iff hp).mp h)
  have hg : x < T^[J] x := Nat.lt_of_mul_lt_mul_left (hs.trans_le hx')
  have h2 : 2^J ≤ T^[J] x := by
    rw [pow_add] at hL
    exact Nat.le_of_mul_le_mul_left (hL.trans hx') (by positivity)
  have hroot : x ∈ denseTail N J 0 := by
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.le_mul_of_pos_left _ (by positivity :
      0<2^h)).trans_lt (hs.trans hy)),?_⟩
    apply Nat.lt_of_mul_lt_mul_right (a:=T^[J] x)
    refine lt_of_le_of_lt (upper J x) ?_
    rw [add_zero,mul_comm 2,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hu : T^[j] m < N := by
    rcases hj with h|⟨_,_,h⟩ <;> omega
  have hv : T^[j] m ∈ visited (denseTail N J 0) N := mem_visited.mpr ⟨hu,x,hroot,k,he⟩
  rcases hj with rfl|⟨_,_,rfl⟩
  · exact Or.inl hv
  exact Or.inr (mem_image.mpr ⟨_,hv,rfl⟩)

theorem cutoff_uniform {b : Bool} {h N a : ℕ} (ha : 0<a)
    (hN : 2^(h+64*a+a) ≤ N) :
    (upto (access b h) N \ upto (accessBy b h (64*a)) N).card * 2^a ≤ 525*N := by
  let J := 64*a
  let U := visited (denseTail N J 0) N
  have hs : upto (access b h) N \ upto (accessBy b h J) N ⊆
      range (2^(h+J)) ∪ (U ∪ U.image (fun z ↦ 3*z+1)) := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    rcases lt_or_ge y (2^(h+J)) with he|he
    · exact mem_union_left _ (mem_range.mpr he)
    exact mem_union_right _ (mem_union.mpr (long_access (by unfold J;omega)
      (mem_range.mp hy) he hb (fun hx ↦ hn (mem_filter.mpr ⟨hy,hx⟩))))
  have hh : 2^(a+64*a) ≤ N := (Nat.pow_le_pow_right (by decide)
    (by omega : a+64*a ≤ h+64*a+a)).trans hN
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  rw [card_range] at hc
  have hu : U.card * 2^a ≤ 262*N := transfer_small hh
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [add_mul,add_mul,← pow_add]
  have ht : 2^(h+J+a) ≤ N := hN
  omega

end
end CollatzVisits

end Transfer

section Access

/-
# Natural densities from forward stability under translation
-/
open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

def hits (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card

def frequency (P : ℕ → Prop) (N : ℕ) := (hits P N:ℝ) / N

lemma hits_step (P : ℕ → Prop) (N : ℕ) :
    hits P (N+1) = hits P N + if P N then 1 else 0 := by
  rw [hits,hits,range_add_one,filter_insert]
  by_cases h : P N <;> simp [h]

lemma hits_le (P : ℕ → Prop) (N : ℕ) : hits P N ≤ N :=
  (card_filter_le _ _).trans (card_range _).le

lemma eventual_bilateral {P : ℕ → Prop} {p B : ℕ} (hp : 0 < p)
    (hP : ∀ n ≥ B, P n → P (n+p)) :
    ∃ D : ℕ, ∀ n ≥ D, P (n+p) ↔ P n := by
  let first (a : ℕ) := sInf {n : ℕ | B ≤ n ∧ n % p = a ∧ P n}
  refine ⟨B+(range p).sup first,fun n hn ↦ ⟨fun h ↦ ?_,hP _ (by omega)⟩⟩
  let m := first (n%p)
  have h0 : B ≤ m ∧ m%p = n%p ∧ P m :=
    Nat.sInf_mem (s:={u : ℕ | B ≤ u ∧ u % p = n%p ∧ P u})
      ⟨n+p,by omega,by simp,h⟩
  have hm : m ≤ n :=
    (le_sup (f:=first) (mem_range.mpr (Nat.mod_lt n hp))).trans (by omega)
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' hm).mp h0.2.1
  have he (k : ℕ) : P (m+p*k) := by
    induction k with
    | zero => simpa using h0.2.2
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact hP _ (by omega) ih
  simpa [← hd,Nat.add_sub_of_le hm] using he d

lemma recurring_count {P : ℕ → Prop} {p D : ℕ}
    (hP : ∀ n ≥ D, P (n+p) ↔ P n) :
    ∃ d : ℕ, ∀ n ≥ D, ∀ k : ℕ, hits P (n+p*k) = hits P n + d*k := by
  have hg : hits P D ≤ hits P (D+p) :=
    card_le_card (filter_subset_filter _ (range_mono (by omega)))
  let d := hits P (D+p) - hits P D
  have h (n : ℕ) (hn : D ≤ n) : hits P (n+p) = hits P n + d := by
    induction n,hn using Nat.le_induction with
    | base => unfold d; omega
    | succ n hn ih =>
      rw [show n+1+p=n+p+1 by omega,hits_step,hits_step,ih]
      simp [hP n hn]
      omega
  refine ⟨d,fun n hn k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← add_assoc,h _ (by omega),ih,Nat.mul_succ,add_assoc]

lemma translated_density {P : ℕ → Prop} {p B : ℕ} (hp : 0 < p)
    (hP : ∀ n ≥ B, P n → P (n+p)) :
    ∃ μ : ℝ, Tendsto (frequency P) atTop (𝓝 μ) := by
  obtain ⟨D,hD⟩ := eventual_bilateral hp hP
  obtain ⟨d,hd⟩ := recurring_count hD
  let μ := (d:ℝ) / p
  have hμ : 0 ≤ μ := by unfold μ;positivity
  refine ⟨μ,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (((D:ℝ)+p)*(1+μ)/ε)
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop (M+1)] with n hn hm
  let a := D + (n-D)%p
  let k := (n-D)/p
  have ha : D ≤ a := Nat.le_add_right _ _
  have hb : a ≤ D+p := Nat.add_le_add_left (Nat.mod_lt _ hp).le _
  have hnk : n = a + p*k := by
    unfold a k;rw [add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hn]
  have hcount : hits P n = hits P a + d*k := by rw [hnk];exact hd _ ha k
  have heq : (hits P n:ℝ) - n*μ = (hits P a:ℝ) - a*μ := by
    rw [hcount,hnk]
    push_cast
    unfold μ
    field_simp
    ring
  have h1 : (hits P a:ℝ) ≤ D+(p:ℝ) := by exact_mod_cast (hits_le _ _).trans hb
  have h2 : (a:ℝ)*μ ≤ (D+(p:ℝ))*μ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hμ
  have h3 : (0:ℝ)< n := by exact_mod_cast (show 0<n by omega)
  have h4 := (div_lt_iff₀ he).mp (hM.trans_le (Nat.cast_le.mpr (show M ≤ n by omega)))
  rw [Real.dist_eq,frequency,div_sub' h3.ne',abs_div,abs_of_pos h3,div_lt_iff₀ h3,heq,
    abs_lt]
  constructor <;> nlinarith

lemma presents_extension {b : Bool} {z y : ℕ} (hy : presents b z y) :
    ∃ r : ℕ, r ≤ 1 ∧ y ≤ 3^r * (z+1) ∧
      ∀ d : ℕ, Even d → presents b (d+z) (y+3^r*d) := by
  rcases hy with rfl|⟨hb,hz,rfl⟩
  · exact ⟨0,by decide,by simp,fun d _ ↦ Or.inl (by simp [add_comm])⟩
  refine ⟨1,le_rfl,by simp,fun d hd ↦ Or.inr ⟨hb,?_,by ring⟩⟩
  rw [Nat.even_iff] at hz hd ⊢;omega

lemma global_slope {h y m j p E : ℕ} (hm : 2^h*m < y) (hy : 2^h*E ≤ y)
    (he : 2^j*y ≤ 3^p*m + E) : 2^(h+j) ≤ 3^p := by
  by_contra! hgt
  have hu := Nat.mul_le_mul_right y (show 3^p+1 ≤ 2^(h+j) from hgt)
  rw [add_mul,one_mul,pow_add,mul_assoc] at hu
  have hl := Nat.mul_le_mul_left (2^h) he
  rw [mul_add,mul_left_comm (2^h) (3^p)] at hl
  have := Nat.mul_lt_mul_of_pos_left hm (by positivity : 0<3^p)
  omega

lemma access_translation {b : Bool} {h J y : ℕ} (hy : 2^h*3^(J+1) ≤ y)
    (ha : accessBy b h J y) : accessBy b h J (y+2*3^(J+1)) := by
  obtain ⟨m,j,hj,hm,he⟩ := ha
  obtain ⟨r,hr,hy',hp⟩ := presents_extension he
  let p := r+odds j m
  have hpk : p ≤ J+1 := by unfold p;have := odds_le j m;omega
  have hsl : 2^(h+j) ≤ 3^p := by
    apply global_slope hm hy
    calc
      _ ≤ 2^j*(3^r*(T^[j] m+1)) := Nat.mul_le_mul_left _ hy'
      _ = 3^r*(2^j*(T^[j] m+1)) := by rw [mul_left_comm]
      _ ≤ 3^r*(3^(odds j m)*m+3^j) := Nat.mul_le_mul_left _ (affine_cap _ _)
      _ ≤ _ := by
        rw [mul_add,← mul_assoc,← pow_add,← pow_add]
        exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _
  let k := 2*3^(J+1-p)
  have hk : 3^p*k = 2*3^(J+1) := by
    unfold k
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hpk]
  refine ⟨2^j*k+m,j,hj,?_,?_⟩
  · rw [mul_add,← mul_assoc,← pow_add,add_comm y,← hk]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hsl) hm
  rw [(lift_block j k m).2,← hk]
  unfold p
  rw [pow_add, mul_assoc]
  exact hp _ (Even.mul_left (even_two_mul _) _)

lemma partial_density (b : Bool) (h J : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (accessBy b h J)) atTop (𝓝 μ) :=
  translated_density (by positivity : 0 < 2*3^(J+1))
    (fun _ h' ↦ access_translation (h:=h) (J:=J) h')

lemma cutoff_distance {b : Bool} {h N a : ℕ} (ha : 0<a) (hN : 2^(h+64*a+a) ≤ N) :
    dist (frequency (access b h) N) (frequency (accessBy b h (64*a)) N) ≤
      525/(2:ℝ)^a := by
  let full := access b h
  let part := accessBy b h (64*a)
  have hsub := by_subset b h (64*a) N
  have hc : hits part N ≤ hits full N := card_le_card hsub
  have hg : (hits full N - hits part N) * 2^a ≤ 525*N := by
    have hm := cutoff_uniform (b:=b) ha hN
    rw [card_sdiff_of_subset hsub] at hm
    exact hm
  have hq : (((hits full N - hits part N):ℕ):ℝ) * 2^a ≤ 525*N := by exact_mod_cast hg
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  rw [Real.dist_eq,frequency,frequency,← sub_div,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hc)) (by positivity)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Nat.cast_sub hc] at hq
  exact hq

/-- For each fixed gain threshold the arithmetic density of targets
ever attained from below the threshold exists. -/
theorem access_density (b : Bool) (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (access b h)) atTop (𝓝 μ) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (2100/ε)
  let a := k+1
  have ha : 0 < a := by unfold a;omega
  have he' : 525/(2:ℝ)^a < ε/4 := by
    have ht : (k:ℝ) < 2^a := by exact_mod_cast
      (show k<2^a from (Nat.lt_succ_self k).trans Nat.lt_two_pow_self)
    have hh := (div_lt_iff₀ he).mp (hk.trans ht)
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨μ,hμ⟩ := partial_density b h (64*a)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hμ (ε/4) (by positivity))
  let N := max M (2^(h+64*a+a))
  have ht (n : ℕ) (hn : N ≤ n) : dist (frequency (access b h) n) μ < ε/2 := by
    obtain ⟨h1,h2⟩ := max_le_iff.mp hn
    apply lt_of_le_of_lt (dist_triangle _ (frequency (accessBy b h (64*a)) n) _)
    have hg := cutoff_distance (b:=b) ha h2
    linarith [hM n h1]
  refine ⟨N,fun n hn ↦ ?_⟩
  exact lt_of_le_of_lt (dist_triangle_right _ _ μ) (by linarith [ht n hn,ht N le_rfl])

end
end CollatzVisits

end Access

section GainLaw

/-
# The natural density of targets attained from smaller ancestors
-/
open CollatzConjecture Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

/-- The target predicate using the ordinary Collatz definition from
Formal Conjectures, with all finite iterate lengths allowed. -/
def amplified (h y : ℕ) : Prop :=
  ∃ m j : ℕ, 2^h*m < y ∧ collatzStep^[j] m = y

lemma access_ordinary (h : ℕ) : access true h = amplified h := by
  funext y
  apply propext
  constructor
  · rintro ⟨m,j,hm,he|⟨_,hh,he⟩⟩
    · exact ⟨m,j+odds j m,hm,by rw [ordinary,he]⟩
    exact ⟨m,j+odds j m+1,hm,by
      rw [Function.iterate_succ_apply',ordinary,collatzStep,if_neg hh,he]⟩
  rintro ⟨m,j,hm,he⟩
  obtain ⟨k,hk|⟨hh,hk⟩⟩ := ordinary_decomposition m j
  · exact ⟨m,k,hm,Or.inl (hk.symm.trans he)⟩
  exact ⟨m,k,hm,Or.inr ⟨rfl,hh,hk.symm.trans he⟩⟩

lemma access_short (h : ℕ) : access false h = gained h := by
  funext y
  simp [access,presents,gained]

def shell (P : ℕ → Prop) (L : ℕ) := (range L).filter fun i ↦ P (L+i)

lemma count_expand (P : ℕ → Prop) (N : ℕ) :
    hits P N = ∑ y ∈ range N, if P y then 1 else 0 := by
  induction N with
  | zero => simp [hits]
  | succ n ih => rw [hits_step,sum_range_succ,ih]

lemma shell_exact (P : ℕ → Prop) (L : ℕ) :
    hits P (2*L) = hits P L + (shell P L).card := by
  rw [two_mul,count_expand,sum_range_add,count_expand]
  congr 1
  exact (count_expand (fun i ↦ P (L+i)) L).symm

lemma shell_frequency (P : ℕ → Prop) (L : ℕ) :
    (2:ℝ) * frequency P (2*L) - frequency P L = ((shell P L).card:ℝ) / L := by
  by_cases hl : L = 0
  · simp [hl,frequency]
  rw [frequency,frequency,shell_exact]
  push_cast
  field_simp
  ring

lemma shell_limit {P : ℕ → Prop} {d : ℝ} (hd : Tendsto (frequency P) atTop (𝓝 d))
    (h : ℕ) :
    Tendsto (fun Q : ℕ ↦ ((shell P (2^(Q+h+h+8))).card:ℝ) / (2:ℝ)^(Q+h+h+8))
      atTop (𝓝 d) := by
  let L := fun Q : ℕ ↦ (2:ℕ)^(Q+h+h+8)
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_id (α:=ℕ))
    intro Q
    exact le_trans (show Q ≤ Q+h+h+8 by omega) Nat.lt_two_pow_self.le
  have h2 : Tendsto (fun Q ↦ 2*L Q) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_left _ (by decide)) hL
  have hg := ((hd.comp h2).const_mul 2).sub (hd.comp hL)
  rw [show 2*d-d=d by ring] at hg
  simpa only [Function.comp_def,shell_frequency,L,Nat.cast_pow,Nat.cast_ofNat] using hg

lemma density_shell_bounds {P : ℕ → Prop} {d : ℝ} (hd : Tendsto (frequency P) atTop (𝓝 d))
    (h A B C : ℕ) (hb : ∀ Q : ℕ, 1000 ≤ Q → 50*h ≤ Q →
      2^(Q+h+h+8) ≤ A*(shell P (2^(Q+h+h+8))).card ∧
      B*(shell P (2^(Q+h+h+8))).card ≤ C*2^(Q+h+h+8)) :
    1 ≤ (A:ℝ)*d ∧ (B:ℝ)*d ≤ C := by
  have hh := shell_limit hd h
  constructor
  · apply ge_of_tendsto (hh.const_mul (A:ℝ))
    filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop (50*h)] with Q h1 h2
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (hb Q h1 h2).1
  apply le_of_tendsto (hh.const_mul (B:ℝ))
  filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop (50*h)] with Q h1 h2
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast (hb Q h1 h2).2

theorem shortcut_gain_density (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (gained h)) atTop (𝓝 μ) ∧
      1 ≤ (1152:ℝ)*(h+1)*4^h*μ ∧ 12*4^h*μ ≤ 13 := by
  obtain ⟨μ,hμ⟩ := access_density false h
  rw [access_short] at hμ
  have hg := density_shell_bounds hμ h (1152*(h+1)*4^h) (12*4^h) 13
    (fun _ h1 h2 ↦ ⟨inverse_square_lower h1 h2,inverse_square_upper h1 h2⟩)
  push_cast at hg
  exact ⟨μ,hμ,hg⟩

theorem ordinary_gain_density (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (amplified h)) atTop (𝓝 μ) ∧
      1 ≤ (1152:ℝ)*(h+1)*4^h*μ ∧ 4*4^h*μ ≤ 13 := by
  obtain ⟨μ,hμ⟩ := access_density true h
  rw [access_ordinary] at hμ
  have hg := density_shell_bounds hμ h (1152*(h+1)*4^h) (4*4^h) 13
    (fun _ h1 h2 ↦ ordinary_inverse_square h1 h2)
  push_cast at hg
  exact ⟨μ,hμ,hg⟩

theorem approximation_error (b : Bool) (h a : ℕ) (ha : 0<a) :
    ∃ d e : ℝ, Tendsto (frequency (access b h)) atTop (𝓝 d) ∧
      Tendsto (frequency (accessBy b h (64*a))) atTop (𝓝 e) ∧
      dist d e ≤ 525 / (2:ℝ)^a := by
  obtain ⟨d,hd⟩ := access_density b h
  obtain ⟨e,he⟩ := partial_density b h (64*a)
  refine ⟨d,e,hd,he,le_of_tendsto (hd.dist he) ?_⟩
  exact (eventually_ge_atTop _).mono fun _ hn ↦ cutoff_distance ha hn

end
end CollatzVisits

end GainLaw
