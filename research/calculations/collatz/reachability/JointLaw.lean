import Excursions
import GainDensity

/-! Independence for shortcut gain tests and the exact ordinary parity correction. -/

section Independence

/-
# Independence of target and source tests via coprime periods
-/
open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

/-- Eventually stable under adding p implies eventual membership in a
fixed union of residue classes. -/
lemma residue_repr {P : ℕ → Prop} {p B : ℕ} (hp : 0 < p)
    (hs : ∀ n ≥ B, P n → P (n+p)) :
    ∃ D : ℕ, ∃ R : Finset ℕ, R ⊆ range p ∧ ∀ n ≥ D, P n ↔ n % p ∈ R := by
  obtain ⟨D,hD⟩ := eventual_bilateral hp hs
  refine ⟨p*D,(range p).filter (fun i ↦ P (i+p*D)),filter_subset _ _,?_⟩
  intro n hn
  rw [mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hp)]
  have hg (j : ℕ) : P (n%p+p*D+p*j) ↔ P (n%p+p*D) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h0 := Nat.le_mul_of_pos_left D hp
      rw [Nat.mul_succ,← add_assoc,hD _ (by omega),ih]
  have hk : D ≤ n/p := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
  have he := hg (n/p-D)
  rw [add_assoc,← mul_add,Nat.add_sub_of_le hk,Nat.mod_add_div] at he
  exact he

def jointClasses (p q : ℕ) (R S : Finset ℕ) :=
  (range (p*q)).filter fun i ↦ i%p ∈ R ∧ i%q ∈ S

lemma joint_card {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {R S : Finset ℕ} (hr : R ⊆ range p) (hs : S ⊆ range q) :
    (jointClasses p q R S).card = R.card * S.card := by
  rw [← card_product]
  apply card_bij (fun i _ ↦ (i%p,i%q))
  · intro i hi
    exact mem_product.mpr (mem_filter.mp hi).2
  · intro i hi j hj hh
    have he := (Nat.modEq_and_modEq_iff_modEq_mul (a:=i) (b:=j) hc).mp
      ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
    change i%(p*q) = j%(p*q) at he
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at he
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let i := (Nat.chineseRemainder hc a b).val
  have hi : i < p*q := Nat.chineseRemainder_lt_mul hc a b hp.ne' hq.ne'
  have he : i%p = a := Eq.trans (Nat.chineseRemainder hc a b).prop.1
    (show a%p=a from Nat.mod_eq_of_lt (mem_range.mp (hr ha)))
  have hf : i%q = b := Eq.trans (Nat.chineseRemainder hc a b).prop.2
    (show b%q=b from Nat.mod_eq_of_lt (mem_range.mp (hs hb)))
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he.symm ▸ ha,hf.symm ▸ hb⟩,Prod.ext he hf⟩

lemma coprime_independence {P Q : ℕ → Prop} {p q B C : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hP : ∀ n ≥ B, P n → P (n+p)) (hQ : ∀ n ≥ C, Q n → Q (n+q))
    {d e : ℝ} (hd : Tendsto (frequency P) atTop (𝓝 d))
    (he : Tendsto (frequency Q) atTop (𝓝 e)) :
    Tendsto (frequency (fun n ↦ P n ∧ Q n)) atTop (𝓝 (d*e)) := by
  obtain ⟨D,R,hR,hD⟩ := residue_repr hp hP
  obtain ⟨E,S,hS,hE⟩ := residue_repr hq hQ
  have hj (n : ℕ) (hn : max D E ≤ n) :
      P n ∧ Q n ↔ n%(p*q) ∈ jointClasses p q R S := by
    obtain ⟨hd',he'⟩ := max_le_iff.mp hn
    rw [jointClasses,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by positivity)),
      Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.mod_mod_of_dvd _ (dvd_mul_left q p),
      hD _ hd',hE _ he']
  have hu := residue_frequency (P:=fun n ↦ P n ∧ Q n) (B:=max D E)
    (R:=jointClasses p q R S) (p:=p*q) (by positivity) (filter_subset _ _) hj
  rw [joint_card hp hq hc hR hS,Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm] at hu
  rw [tendsto_nhds_unique hd (residue_frequency hp hR hD),
    tendsto_nhds_unique he (residue_frequency hq hS hE)]
  exact hu


lemma joint_mem {P : ℕ → Prop} {n N : ℕ} : n ∈ upto P N ↔ n ∈ range N ∧ P n := mem_filter

lemma joint_below {P Q P' Q' : ℕ → Prop}
    (hp : ∀ n, P' n → P n) (hq : ∀ n, Q' n → Q n) (N : ℕ) :
    frequency (fun n ↦ P' n ∧ Q' n) N ≤ frequency (fun n ↦ P n ∧ Q n) N := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  change upto (fun n ↦ P' n ∧ Q' n) N ⊆ upto (fun n ↦ P n ∧ Q n) N
  intro n hn
  obtain ⟨hn,h1,h2⟩ := joint_mem.mp hn
  exact joint_mem.mpr ⟨hn,hp n h1,hq n h2⟩

lemma joint_above {P Q P' Q' : ℕ → Prop}
    (hp : ∀ n, P' n → P n) (hq : ∀ n, Q' n → Q n) (N : ℕ) :
    frequency (fun n ↦ P n ∧ Q n) N ≤ frequency (fun n ↦ P' n ∧ Q' n) N +
      (frequency P N - frequency P' N) + (frequency Q N - frequency Q' N) := by
  have hs : upto (fun n ↦ P n ∧ Q n) N ⊆
      (upto (fun n ↦ P' n ∧ Q' n) N ∪
      (upto P N \ upto P' N)) ∪
      (upto Q N \ upto Q' N) := by
    intro n hn
    obtain ⟨hn,ha,hb⟩ := joint_mem.mp hn
    by_cases hc : P' n
    · by_cases hd : Q' n
      · exact mem_union_left _ (mem_union_left _ (joint_mem.mpr ⟨hn,hc,hd⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨joint_mem.mpr ⟨hn,hb⟩,fun h ↦ hd (joint_mem.mp h).2⟩)
    exact mem_union_left _ (mem_union_right _
      (mem_sdiff.mpr ⟨joint_mem.mpr ⟨hn,ha⟩,fun h ↦ hc (joint_mem.mp h).2⟩))
  have hu := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 : upto P' N ⊆ upto P N :=
    fun _ h ↦ joint_mem.mpr ⟨(joint_mem.mp h).1,hp _ (joint_mem.mp h).2⟩
  have h2 : upto Q' N ⊆ upto Q N :=
    fun _ h ↦ joint_mem.mpr ⟨(joint_mem.mp h).1,hq _ (joint_mem.mp h).2⟩
  rw [card_sdiff_of_subset h1,card_sdiff_of_subset h2] at hu
  have hh := (Nat.cast_le (α:=ℝ)).mpr hu
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (card_le_card h1),Nat.cast_sub (card_le_card h2)] at hh
  unfold frequency hits
  rw [← sub_div,← sub_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem independence_limit {P Q : ℕ → Prop} {d e : ℝ}
    (hd : Tendsto (frequency P) atTop (𝓝 d)) (he : Tendsto (frequency Q) atTop (𝓝 e))
    (A B : ℕ → ℕ → Prop) (a b : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 e))
    (hp : ∀ k n, A k n → P n) (hq : ∀ k n, B k n → Q n)
    (hA : ∀ k, Tendsto (frequency (A k)) atTop (𝓝 (a k)))
    (hB : ∀ k, Tendsto (frequency (B k)) atTop (𝓝 (b k)))
    (hjoint : ∀ k, Tendsto (frequency (fun n ↦ A k n ∧ B k n)) atTop (𝓝 (a k*b k))) :
    Tendsto (frequency (fun n ↦ P n ∧ Q n)) atTop (𝓝 (d*e)) := by
  apply tendsto_order.2
  constructor
  · intro C hC
    obtain ⟨k,hk⟩ := ((ha.mul hb).eventually (lt_mem_nhds hC)).exists
    filter_upwards [(hjoint k).eventually (lt_mem_nhds hk)] with N hN
    exact hN.trans_le (joint_below (hp k) (hq k) N)
  intro C hC
  have hl := ((ha.mul hb).add ((tendsto_const_nhds (x:=d)).sub ha)).add
    ((tendsto_const_nhds (x:=e)).sub hb)
  rw [sub_self,sub_self,add_zero,add_zero] at hl
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds hC)).exists
  have hh := ((hjoint k).add (hd.sub (hA k))).add (he.sub (hB k))
  filter_upwards [hh.eventually (gt_mem_nhds hk)] with N hN
  exact (joint_above (hp k) (hq k) N).trans_lt hN
end
end CollatzVisits

end Independence

section PastFuture

/-
# Past gain and the first future excursion are independent in density

The unrestricted shortcut past is approximated by events of ternary
period. Future excursions are approximated by events of binary period.
The finite tests are independent by Chinese remaindering. The two error
bounds give the same equality in the limit.
-/
open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

lemma shortcut_translation {h J y : ℕ} (hy : 2^h*3^J ≤ y)
    (ha : accessBy false h J y) : accessBy false h J (y+3^J) := by
  obtain ⟨m,j,hj,hm,he|⟨he,_⟩⟩ := ha
  · have hp : odds j m ≤ J := (odds_le _ _).trans hj
    have hs : 2^(h+j) ≤ 3^(odds j m) := by
      apply global_slope hm hy
      rw [← he]
      have hb := affine_cap j m
      rw [mul_add,mul_one] at hb
      exact (Nat.le_add_right _ _).trans (hb.trans
        (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hj) _))
    let k := 3^(J-odds j m)
    have hk : 3^(odds j m)*k = 3^J := by unfold k;rw [← pow_add,Nat.add_sub_of_le hp]
    refine ⟨2^j*k+m,j,hj,?_,Or.inl ?_⟩
    · rw [mul_add,← mul_assoc,← pow_add,add_comm y,← hk]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hs) hm
    rw [(lift_block j k m).2,he,hk,add_comm]
  cases he

def pastRatio (h k : ℕ) := (partial_density false h (64*(k+1))).choose
def futureDensity (g : ℕ) := (excursion_density g).choose

lemma pastRatio_spec (h k : ℕ) :
    Tendsto (frequency (accessBy false h (64*(k+1)))) atTop (𝓝 (pastRatio h k)) :=
  (partial_density false h (64*(k+1))).choose_spec

lemma futureDensity_spec (g : ℕ) :
    Tendsto (frequency (excursion g)) atTop (𝓝 (futureDensity g)) :=
  (excursion_density g).choose_spec

lemma past_limit (h : ℕ) : Tendsto (pastRatio h) atTop (𝓝 (gainDensity false h)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(tendsto_order.1 half_limit).2 (ε/525) (by positivity)] with k hk
  obtain ⟨d,e,hd,he',heq⟩ := approximation_error false h (k+1) (Nat.succ_pos _)
  rw [tendsto_nhds_unique hd (gainDensity_spec false h),
    tendsto_nhds_unique he' (pastRatio_spec h k)] at heq
  rw [dist_comm]
  apply heq.trans_lt
  have hl : (1/2:ℝ)^(k+1) < ε/525 := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_succ k)).trans_lt hk
  rw [div_pow,one_pow] at hl
  rw [show (525:ℝ)/2^(k+1) = 1/2^(k+1)*525 by ring]
  exact (lt_div_iff₀ (by norm_num : (0:ℝ)<525)).mp hl

lemma future_limit (g : ℕ) :
    Tendsto (fun k ↦ excRatio g (27*k)) atTop (𝓝 (futureDensity g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(tendsto_order.1 half_limit).2 ε he] with k hk
  rw [dist_comm]
  exact (excursion_approx (futureDensity_spec g) k).trans_lt hk

lemma exc_translation {g t n : ℕ} (hn : 3^t ≤ n) (he : excBy g t n) :
    excBy g t (n+2^t) := by
  rw [exc_test (hn.trans (Nat.le_add_right n (2^t))),Nat.add_mod_right]
  exact (exc_test hn).mp he

lemma coprime_finite (h g J t : ℕ) {d e : ℝ}
    (hd : Tendsto (frequency (accessBy false h J)) atTop (𝓝 d))
    (he : Tendsto (frequency (excBy g t)) atTop (𝓝 e)) :
    Tendsto (frequency (fun n ↦ accessBy false h J n ∧ excBy g t n)) atTop (𝓝 (d*e)) :=
  coprime_independence (P:=accessBy false h J) (Q:=excBy g t)
    (B:=2^h*3^J) (C:=3^t) (p:=3^J) (q:=2^t) (by positivity) (by positivity)
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
    (fun n hn ↦ shortcut_translation (h:=h) (J:=J) (y:=n) hn)
    (fun n hn ↦ exc_translation (g:=g) (t:=t) (n:=n) hn) hd he

theorem shortcut_independence (h g : ℕ) :
    Tendsto (frequency (fun n ↦ gained h n ∧ excursion g n))
      atTop (𝓝 (gainDensity false h * futureDensity g)) := by
  rw [← access_short]
  apply independence_limit (gainDensity_spec false h) (futureDensity_spec g)
    (fun k ↦ accessBy false h (64*(k+1))) (fun k ↦ excBy g (27*k))
    (pastRatio h) (fun k ↦ excRatio g (27*k)) (past_limit h) (future_limit g)
  · rintro _ _ ⟨m,j,_,hm,he⟩
    exact ⟨m,j,hm,he⟩
  · rintro _ _ ⟨j,_,hp,he⟩
    exact ⟨j,hp,he⟩
  · exact pastRatio_spec h
  · exact fun k ↦ excBy_density g (27*k)
  intro k
  exact coprime_finite h g (64*(k+1)) (27*k) (pastRatio_spec h k) (excBy_density g (27*k))
end
end CollatzVisits

end PastFuture

section OrdinaryJoint

/-
# Conditional frequencies of future excursions

For the ordinary map, an excursion must begin at an odd input. At odd
targets, shortcut and ordinary access agree. Thus in the product formula
the backward factor is the shortcut density even for the ordinary map.
-/
open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

lemma odd_gain_iff {y : ℕ} (hy : Odd y) (h : ℕ) : amplified h y ↔ gained h y := by
  constructor
  · rintro ⟨m,j,hm,hj⟩
    have hn : ¬Even y := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hy;omega
    obtain ⟨k,hk⟩ := odd_on_path ⟨j,hj⟩ hn
    exact ⟨m,k,hm,hk⟩
  rintro ⟨m,j,hm,hj⟩
  exact ⟨m,j+odds j m,hm,by rw [ordinary,hj]⟩

theorem ordinary_joint (h g : ℕ) :
    Tendsto (frequency (fun n ↦ amplified h n ∧ ordinaryExcursion g n))
      atTop (𝓝 (gainDensity false h * futureDensity (g-1))) := by
  have he : (fun n ↦ amplified h n ∧ ordinaryExcursion g n) =
      (fun n ↦ gained h n ∧ excursion (g-1) n) := by
    rw [ordinary_excursion_eq]
    funext n
    apply propext
    by_cases hn : excursion (g-1) n
    · rw [odd_gain_iff (excursion_odd hn)]
    simp [hn]
  rw [he]
  exact shortcut_independence h (g-1)

lemma gainDensity_pos (b : Bool) (h : ℕ) : 0 < gainDensity b h := by
  by_contra! he
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 6912*4^h) he
  linarith [(gainDensity_bound b h).1]

/-- Conditioning on arbitrarily large past gains leaves all future
excursion probabilities unchanged, with each threshold fixed before
taking the height limit. -/
theorem conditional_future (h g : ℕ) :
    Tendsto (fun N : ℕ ↦ (hits (fun n ↦ gained h n ∧ excursion g n) N:ℝ) /
      hits (gained h) N) atTop (𝓝 (futureDensity g)) := by
  have hh := gainDensity_spec false h
  rw [access_short] at hh
  have hv := (shortcut_independence h g).div hh (gainDensity_pos false h).ne'
  rw [mul_div_cancel_left₀ _ (gainDensity_pos false h).ne'] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  exact div_div_div_cancel_right₀ hn _ _

theorem joint_quantitative (h g : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (fun n ↦ gained h n ∧ excursion g n))
      atTop (𝓝 μ) ∧ 1 ≤ 41472*4^h*2^g*μ ∧ 12*4^h*2^g*μ ≤ 13 := by
  refine ⟨_,shortcut_independence h g,?_,?_⟩
  · have ha := (gainDensity_bound false h).1
    have hb := excursion_lower (futureDensity_spec g)
    have hc := mul_le_mul ha hb (by norm_num) (zero_le_one.trans ha)
    linarith
  obtain ⟨μ,hm,_,hu⟩ := inverse_square_density h
  have ha := gainDensity_spec false h
  rw [access_short] at ha
  rw [tendsto_nhds_unique hm ha] at hu
  have hb := excursion_upper (futureDensity_spec g)
  have hg := excursion_lower (futureDensity_spec g)
  have hp : 0 ≤ 2^g*futureDensity g := by linarith
  have hc := mul_le_mul hu hb hp (by norm_num)
  linarith
end
end CollatzVisits

end OrdinaryJoint

section ParityLaw

/-
# Exact conversion between ordinary and shortcut gain densities

At a positive dyadic threshold index, ordinary access to an even target
is equivalent to shortcut access to half that target at the preceding
threshold. Access to odd targets is unchanged. Independence at threshold
zero then yields an exact identity of densities.
-/
open CollatzConjecture Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

theorem even_gain_iff (h y : ℕ) : amplified (h+1) (2*y) ↔ gained h y := by
  constructor
  · rintro ⟨m,k,hm,he⟩
    rw [pow_succ',mul_assoc] at hm
    obtain ⟨j,hj|⟨ht,hj⟩⟩ := ordinary_decomposition m k
    · refine ⟨m,j+1,Nat.lt_of_mul_lt_mul_left hm,?_⟩
      rw [Function.iterate_succ_apply',← hj,he,T,if_pos (even_two_mul _)]
      omega
    refine ⟨m,j+1,Nat.lt_of_mul_lt_mul_left hm,?_⟩
    rw [Function.iterate_succ_apply']
    have := peel_odd ht
    omega
  rintro ⟨m,j,hm,hj⟩
  have hh : 2^(h+1)*m < 2*y := by rw [pow_succ',mul_assoc]; omega
  cases j with
  | zero =>
    rw [Function.iterate_zero_apply] at hj
    have := Nat.le_mul_of_pos_left m (show 0<2^h by positivity)
    omega
  | succ j =>
    rw [Function.iterate_succ_apply'] at hj
    by_cases he : Even (T^[j] m)
    · exact ⟨m,j+odds j m,hh,by rw [ordinary,← hj,peel_even he]⟩
    refine ⟨m,j+odds j m+1,hh,?_⟩
    rw [Function.iterate_succ_apply',ordinary,collatzStep,if_neg he,← hj,peel_odd he]

lemma access_even_count (h N : ℕ) :
    hits (amplified (h+1)) (2*N) =
      hits (fun n ↦ gained (h+1) n ∧ excursion 0 n) (2*N) + hits (gained h) N := by
  induction N with
  | zero => simp [hits]
  | succ N ih =>
    rw [Nat.mul_succ,show 2*N+2=2*N+1+1 by rfl,hits_step,hits_step,ih,hits_step,hits_step,
      hits_step,even_gain_iff,odd_gain_iff (show Odd (2*N+1) from ⟨N,rfl⟩)]
    simp only [excursion_zero,Nat.odd_iff]
    have h1 : 2*N%2 ≠ 1 := by omega
    have h2 : (2*N+1)%2 = 1 := by omega
    simp only [h2,and_true,h1,and_false,if_false]
    omega

lemma access_even_frequency (h N : ℕ) :
    frequency (amplified (h+1)) (2*N) =
      frequency (fun n ↦ gained (h+1) n ∧ excursion 0 n) (2*N) + frequency (gained h) N / 2 := by
  rw [frequency,frequency,frequency,access_even_count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases hn : N=0
  · simp [hn]
  field_simp

theorem ordinary_density_identity (h : ℕ) :
    gainDensity true (h+1) = (gainDensity false (h+1) + gainDensity false h)/2 := by
  have ht : Tendsto (fun N : ℕ ↦ 2*N) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_left _ (by decide)) (tendsto_id (α:=ℕ))
  have hu := gainDensity_spec true (h+1)
  rw [access_ordinary] at hu
  have hf := gainDensity_spec false h
  rw [access_short] at hf
  have he := shortcut_independence (h+1) 0
  rw [tendsto_nhds_unique (futureDensity_spec 0) excursion_half] at he
  have hl := ((he.comp ht).add (hf.div_const 2))
  rw [show gainDensity false (h+1)*(1/2)+gainDensity false h/2 =
    (gainDensity false (h+1) + gainDensity false h)/2 by ring] at hl
  exact tendsto_nhds_unique (hu.comp ht) (hl.congr' (Eventually.of_forall
    fun N ↦ (access_even_frequency h N).symm))

lemma shortcut_exact_bounds (h : ℕ) :
    1 ≤ 6912*4^h*gainDensity false h ∧ 12*4^h*gainDensity false h ≤ 13 := by
  obtain ⟨μ,hμ,hl,hu⟩ := inverse_square_density h
  have hd := gainDensity_spec false h
  rw [access_short] at hd
  rw [tendsto_nhds_unique hd hμ]
  exact ⟨hl,hu⟩

theorem ordinary_positive_bounds (h : ℕ) :
    5 ≤ 13824*4^(h+1)*gainDensity true (h+1) ∧
    24*4^(h+1)*gainDensity true (h+1) ≤ 65 := by
  rw [ordinary_density_identity]
  have h1 := shortcut_exact_bounds h
  have h2 := shortcut_exact_bounds (h+1)
  rw [pow_succ] at h2 ⊢
  constructor <;> linarith

/-- Shortcut gains are strictly rarer after increasing the threshold
by a factor 128. -/
theorem seven_scales (h : ℕ) : gainDensity false (h+7) < gainDensity false h := by
  have h1 := (shortcut_exact_bounds h).1
  have h2 := (shortcut_exact_bounds (h+7)).2
  rw [pow_add] at h2
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 4^h)
  linarith

theorem parity_gap (h : ℕ) :
    ∃ j : ℕ, h < j ∧ j ≤ h+7 ∧ gainDensity false j < gainDensity true j := by
  by_contra! hnone
  have hstep (i : ℕ) (hi : i < 7) :
      gainDensity false (h+i) ≤ gainDensity false (h+i+1) := by
    have hg := hnone (h+i+1) (by omega) (by omega)
    rw [ordinary_density_identity] at hg
    linarith
  have hh (k : ℕ) (hk : k ≤ 7) : gainDensity false h ≤ gainDensity false (h+k) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (hstep k hk)
  exact (seven_scales h).not_ge (hh 7 le_rfl)
end
end CollatzVisits

end ParityLaw
