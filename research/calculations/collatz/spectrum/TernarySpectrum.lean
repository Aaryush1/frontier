import GainAsymptotics

/-! Dimension in probability and sharp ternary covering thresholds for the high-gain law. -/

section WordPush

/-
# Passing from the incoming tilted words to ternary sets

A successful incoming t-step word with q odd letters fixes the
endpoint modulo 3^q. The limiting law can therefore be sandwiched by
the weighted word counts from any sufficiently deep selection.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def wordMass (t : ℕ) (S : Finset ℕ) := ∑ a ∈ S, wordWeight t a

lemma word_nonneg (t a : ℕ) : 0 ≤ wordWeight t a := by unfold wordWeight; positivity

lemma wordMass_mono (t : ℕ) {S U : Finset ℕ} (h : S ⊆ U) : wordMass t S ≤ wordMass t U :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ word_nonneg _ _)

lemma wordMass_union (t : ℕ) (S U : Finset ℕ) :
    wordMass t (S ∪ U) ≤ wordMass t S + wordMass t U := by
  have hh : 0 ≤ ∑ a ∈ S ∩ U, wordWeight t a := sum_nonneg fun _ _ ↦ word_nonneg t _
  unfold wordMass
  exact (le_add_of_nonneg_right hh).trans_eq sum_union_inter

lemma cover_word_count {P : ℕ → Prop} {r : ℝ} {S : Finset ℕ} {t : ℕ} (hr : 2^t < r)
    (hs : ∀ a < 2^t, ∀ y, P y → terminal t a r y → a ∈ S) (N : ℕ) :
    hits (fun n ↦ past r n ∧ P n) N ≤ ∑ a ∈ S, hits (terminal t a r) N := by
  simp_rw [count_expand]
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro y _
  split
  · rename_i h
    obtain ⟨a,ha⟩ := card_pos.mp (labels_cover hr h.1)
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    have hm := hs _ (mem_range.mp ha) _ h.2 ht
    apply le_trans _ (single_le_sum (f:=fun a ↦ if terminal t a r y then 1 else (0:ℕ))
      (fun _ _ ↦ Nat.zero_le _) hm)
    simp [ht]
  exact Nat.zero_le _

lemma cover_weight {k : ℕ} {P : ℕ → Prop} (hP : Tri k P) {S : Finset ℕ} {t : ℕ}
    (ht : S ⊆ range (2^t))
    (hs : ∀ (r : ℝ), ∀ a < 2^t, ∀ y, P y → terminal t a r y → a ∈ S) :
    law P ≤ wordMass t S := by
  apply le_of_tendsto_of_tendsto (law_limit hP)
    (tendsto_finsetSum S (fun a _ ↦ word_limit t a))
  filter_upwards [eventually_gt_atTop ((2:ℝ)^t)] with r hr
  have h1 : 1 < r := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans_lt hr
  apply le_of_tendsto_of_tendsto' (fraction_limit hP h1)
    (tendsto_finsetSum S (fun a ha ↦ fraction_word hr (mem_range.mp (ht ha))))
  intro N
  unfold fraction wordFraction
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast cover_word_count hr (hs r) N

def cylinder (k : ℕ) (A : Finset ℕ) := fun y : ℕ ↦ y%3^k ∈ A

lemma cylinder_tri (k : ℕ) (A : Finset ℕ) : Tri k (cylinder k A) := by
  intro y
  simp [cylinder]

lemma terminal_class {k t a y : ℕ} {r : ℝ} (hq : k ≤ odds t a) (ht : terminal t a r y) :
    y%3^k = T^[t] a % 3^k := by
  obtain ⟨z,_,_,ha,_,rfl,_⟩ := ht
  have h : 2^t*(z/2^t)+a=z := by rw [←ha,add_comm,Nat.mod_add_div]
  have hh := (lift_block t (z/2^t) a).2
  rw [h] at hh
  rw [hh]
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
  rw [hb,pow_add,mul_assoc,Nat.mul_add_mod]

def imageAt (k t : ℕ) (A : Finset ℕ) :=
  (range (2^t)).filter (fun a ↦ T^[t] a % 3^k ∈ A)

def shallow (k t : ℕ) :=
  (range (2^t)).filter (fun a ↦ odds t a < k)

lemma cylinder_upper (k t : ℕ) (A : Finset ℕ) :
    law (cylinder k A) ≤ wordMass t (shallow k t) + wordMass t (imageAt k t A) := by
  apply le_trans _ (wordMass_union _ _ _)
  apply cover_weight (cylinder_tri k A)
    (union_subset (filter_subset _ _) (filter_subset _ _))
  intro r a ha y hy ht
  by_cases h : odds t a < k
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr ha,h⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr ha,?_⟩)
  rwa [← terminal_class (le_of_not_gt h) ht]

lemma cylinder_lower (k t : ℕ) (A : Finset ℕ)
    (hh : ∀ a < 2^t, k ≤ odds t a → T^[t] a%3^k ∈ A) :
    1 - wordMass t (shallow k t) ≤ law (cylinder k A) := by
  have hP := cylinder_tri k A
  have he := share_complement hP
  have h1 : law (cylinder k A) + law (neg (cylinder k A)) = 1 := by
    have hl := (law_limit hP).add (law_limit hP.negate)
    apply tendsto_nhds_unique hl
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [←add_div,he,div_self (density_pos hr).ne']
  have h2 : law (neg (cylinder k A)) ≤ wordMass t (shallow k t) := by
    apply cover_weight hP.negate (filter_subset _ _)
    intro r a ha y hy ht
    refine mem_filter.mpr ⟨mem_range.mpr ha,lt_of_not_ge (fun h ↦ hy ?_)⟩
    rw [cylinder,terminal_class h ht]
    exact hh a ha h
  linarith
end Scales
end
end CollatzVisits

end WordPush

section WordVariance

/-
# Concentration of the incoming odd count

The exact second central moment under the tilted law follows by
pairing the two binary lifts of each residue.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma lift_sum (f : ℕ → ℝ) (t n : ℕ) :
    f (odds (t+1) n) + f (odds (t+1) (2^t+n)) =
      f (odds t n) + f (odds t n + 1) := by
  obtain ⟨h1,h2⟩ := lift_block t 1 n
  simp only [mul_one] at h1 h2
  have ho : Odd (3^(odds t n)) := (by decide : Odd 3).pow
  rw [Nat.odd_iff] at ho
  rw [odds_last,odds_last,h1,h2]
  by_cases hn : Even (T^[t] n)
  · have hn' : ¬ Even (3^(odds t n)+T^[t] n) := by rw [Nat.even_iff] at hn ⊢;omega
    rw [if_pos hn,if_neg hn',add_zero]
  have hn' : Even (3^(odds t n)+T^[t] n) := by rw [Nat.even_iff] at hn ⊢;omega
  rw [if_neg hn,if_pos hn',add_zero,add_comm]

def variation (t n : ℕ) := wordWeight t n * (4*(odds t n:ℝ)-3*t)^2

lemma pair_variation (t n : ℕ) :
    variation (t+1) n + variation (t+1) (2^t+n) =
      variation t n + 3*wordWeight t n := by
  unfold variation wordWeight
  have hh := lift_sum (fun q ↦ (3:ℝ)^q/4^(t+1) * (4*q-3*(↑(t+1):ℝ))^2) t n
  rw [hh]
  push_cast
  rw [pow_succ,pow_succ]
  ring

lemma exact_variance (t : ℕ) : ∑ a ∈ range (2^t), variation t a = 3*(t:ℝ) := by
  induction t with
  | zero => simp [variation]
  | succ t ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    simp_rw [pair_variation]
    rw [sum_add_distrib,←mul_sum,weight_total,ih]
    push_cast
    ring

def atypical (t d : ℕ) :=
  (range (2^t)).filter fun a ↦ (d:ℝ) ≤ |4*(odds t a:ℝ) - 3*t|

lemma atypical_weight (t : ℕ) {d : ℕ} (hd : 0 < d) :
    wordMass t (atypical t d) ≤ 3*t/(d:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity),wordMass,sum_mul,←exact_variance]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun a _ _ ↦ mul_nonneg (word_nonneg t a) (sq_nonneg _)) :
    (∑ a ∈ atypical t d, variation t a) ≤ _)
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (word_nonneg t a)
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ (d:ℝ)) (mem_filter.mp ha).2 2

def largeError (t : ℕ) :=
  (range (2^t)).filter fun a ↦ budget t * 3^(odds t a) ≤ liftError t a

lemma largeError_weight {t : ℕ} (ht : 0 < t) :
    wordMass t (largeError t) ≤ 1/(4*((t:ℝ)+1)) := by
  have he : ∑ a ∈ largeError t, 4*(budget t*3^(odds t a)) ≤ t*4^t := by
    apply le_trans _ (le_of_eq (show (∑ a ∈ range (2^t), 4*liftError t a)=t*4^t from by
      simpa [level] using lift_error_mass t 1 0 (by decide)))
    apply le_trans _ (sum_le_sum_of_subset (show largeError t ⊆ range (2^t) from filter_subset _ _))
    exact sum_le_sum fun a ha ↦ Nat.mul_le_mul_left 4 (mem_filter.mp ha).2
  rw [←mul_sum,←mul_sum,budget] at he
  have hg := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at hg
  unfold wordMass wordWeight
  rw [←sum_div]
  field_simp
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<t)
  linarith
end Scales
end
end CollatzVisits

end WordVariance

section CylinderPack

/-
# Encoding aligned words by their ternary projection

Once the odd count is fixed, the projection of the endpoint modulo
3^k and the quotient of the affine error by 3^k recover the word.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def rounded (k t d : ℕ) (A : Finset ℕ) :=
  (range (2^t)).filter fun a ↦ k ≤ odds t a ∧ odds t a ≤ k+d ∧
    liftError t a < budget t * 3^(odds t a) ∧ T^[t] a % 3^k ∈ A

def encoding (k t a : ℕ) := (odds t a, T^[t] a % 3^k, liftError t a / 3^k)

lemma encoding_injective (k t d : ℕ) (A : Finset ℕ) :
    Set.InjOn (encoding k t) ↑(rounded k t d A) := by
  intro n hn m hm he
  obtain ⟨hn,hnq,_⟩ := mem_filter.mp hn
  obtain ⟨hm,hmq,_⟩ := mem_filter.mp hm
  have hq : odds t n = odds t m := congrArg Prod.fst he
  have hp : T^[t] n ≡ T^[t] m [MOD 3^k] := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) he
  have hd : liftError t n / 3^k = liftError t m / 3^k := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) he
  have h1 := (lift_error_congr (t:=t) (n:=n) rfl).of_dvd
    (pow_dvd_pow (3:ℕ) hnq)
  have h2 := (lift_error_congr (t:=t) (n:=m) rfl).of_dvd
    (pow_dvd_pow (3:ℕ) hmq)
  have hu : liftError t n % 3^k = liftError t m % 3^k :=
    h1.trans ((hp.mul_left (2^t)).trans h2.symm)
  have heq : liftError t n = liftError t m := by
    rw [← Nat.mod_add_div (liftError t n) (3^k),hu,hd,Nat.mod_add_div]
  have hv : liftError t n + 3^(odds t n)*n ≡ liftError t m + 3^(odds t m)*m [MOD 2^t] := by
    rw [lift_error_id,lift_error_id,Nat.ModEq]
    simp
  rw [heq,hq] at hv
  have hl : n % 2^t = m % 2^t :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow t _ (by decide : Nat.Coprime 2 3))
      (Nat.ModEq.add_left_cancel' _ hv)
  rwa [Nat.mod_eq_of_lt (mem_range.mp hn),Nat.mod_eq_of_lt (mem_range.mp hm)] at hl

lemma rounded_count (k t d : ℕ) (A : Finset ℕ) :
    (rounded k t d A).card ≤ (t+1) * (A.card * (budget t * 3^d)) := by
  have hs : (rounded k t d A).image (encoding k t) ⊆
      range (t+1) ×ˢ (A ×ˢ range (budget t * 3^d)) := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,hh,he,ha⟩ := mem_filter.mp hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (odds_le t n)),
      mem_product.mpr ⟨ha,mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_)⟩⟩
    rw [mul_assoc,←pow_add,add_comm d k]
    exact he.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh))
  have hu := card_le_card hs
  rw [card_image_iff.mpr (encoding_injective _ _ _ _),card_product,card_product,
    card_range,card_range] at hu
  exact hu

lemma rounded_mass (k t d : ℕ) (A : Finset ℕ) :
    wordMass t (rounded k t d A) ≤
      A.card*(t:ℝ)*(t+1)^2*3^(k+2*d)/4^t := by
  have h1 : wordMass t (rounded k t d A) ≤
      (rounded k t d A).card * ((3:ℝ)^(k+d)/4^t) := by
    rw [wordMass]
    refine (sum_le_card_nsmul _ _ _ (fun a ha ↦ ?_)).trans_eq (by rw [nsmul_eq_mul])
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp ha).2.2.1
  have h2 := (Nat.cast_le (α:=ℝ)).mpr (rounded_count k t d A)
  push_cast at h2
  apply (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans
  unfold budget
  push_cast
  rw [pow_add,pow_add,show 2*d=d+d by omega,pow_add]
  apply le_of_eq
  ring
end Scales
end
end CollatzVisits

end CylinderPack

section CylinderBounds

/-
# Finite bounds for concentration of the ternary target law

If the expected odd count 3t/4 is between k+d/4 and k+3d/4,
most of the weight lies on words with between k and k+d odd steps.
A set covering almost all the weight has size close to 4^t/3^k
up to polynomial factors and a factor of 3^(2d).
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def carrier (k t : ℕ) :=
  ((range (2^t)).filter (fun a ↦ k ≤ odds t a)).image (fun a ↦ T^[t] a % 3^k)

lemma carrier_range (k t : ℕ) : carrier k t ⊆ range (3^k) := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

lemma carrier_count (k t : ℕ) : (carrier k t).card * 3^k ≤ 4^t := by
  let S := (range (2^t)).filter (fun a ↦ k ≤ odds t a)
  have hv := multiplier_mass t 1 0 (by decide)
  simp only [level,one_mul,add_zero] at hv
  calc
    _ ≤ S.card * 3^k := Nat.mul_le_mul_right _ card_image_le
    _ = ∑ _ ∈ S, 3^k := by simp
    _ ≤ ∑ a ∈ S, 3^(odds t a) :=
      sum_le_sum (fun _ ha ↦ Nat.pow_le_pow_right (by decide) (mem_filter.mp ha).2)
    _ ≤ ∑ a ∈ range (2^t), 3^(odds t a) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := hv

lemma typical_odds {k t d a : ℕ} (hl : 4*k+d ≤ 3*t) (hu : 3*t ≤ 4*k+3*d)
    (ha : a < 2^t) (hn : a ∉ atypical t d) : k ≤ odds t a ∧ odds t a ≤ k+d := by
  have h : |4*(odds t a:ℝ)-3*t| < d :=
    lt_of_not_ge (fun he ↦ hn (mem_filter.mpr ⟨mem_range.mpr ha,he⟩))
  have h1 : 4*(k:ℝ)+d ≤ 3*t := by exact_mod_cast hl
  have h2 : 3*(t:ℝ) ≤ 4*k+3*d := by exact_mod_cast hu
  rw [abs_lt] at h
  constructor
  · exact Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  exact Nat.cast_le (α:=ℝ) |>.mp (by push_cast;linarith)

theorem carrier_law {k t d : ℕ} (hl : 4*k+d ≤ 3*t) (hu : 3*t ≤ 4*k+3*d) (hd : 0 < d) :
    1 - 3*t/(d:ℝ)^2 ≤ law (cylinder k (carrier k t)) := by
  have hs : shallow k t ⊆ atypical t d := by
    intro a ha
    obtain ⟨ha,hq⟩ := mem_filter.mp ha
    by_contra hn
    exact hq.not_ge (typical_odds hl hu (mem_range.mp ha) hn).1
  apply le_trans _ (cylinder_lower k t (carrier k t)
    (fun a ha hq ↦ mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,hq⟩,rfl⟩))
  linarith [(wordMass_mono _ hs).trans (atypical_weight _ hd)]

theorem cylinder_law_bound {k t d : ℕ} (hl : 4*k+d ≤ 3*t)
    (hu : 3*t ≤ 4*k+3*d) (hd : 0 < d) (A : Finset ℕ) :
    law (cylinder k A) ≤ 3*t/(d:ℝ)^2 + 1/(4*((t:ℝ)+1)) +
      A.card*(t:ℝ)*(t+1)^2*3^(k+2*d)/4^t := by
  have ht : 0 < t := by omega
  let S := (atypical t d ∪ largeError t) ∪ rounded k t d A
  have hsub : S ⊆ range (2^t) :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hc : law (cylinder k A) ≤ wordMass t S := by
    apply cover_weight (cylinder_tri k A) hsub
    intro r a ha y hy hty
    by_cases h1 : a ∈ atypical t d
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : a ∈ largeError t
    · exact mem_union_left _ (mem_union_right _ h2)
    obtain ⟨hq,hq'⟩ := typical_odds hl hu ha h1
    have he : liftError t a < budget t * 3^(odds t a) :=
      lt_of_not_ge (fun h ↦ h2 (mem_filter.mpr ⟨mem_range.mpr ha,h⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr ha,hq,hq',he,?_⟩)
    rwa [←terminal_class hq hty]
  apply hc.trans
  apply (wordMass_union _ _ _).trans
  exact add_le_add ((wordMass_union _ _ _).trans
    (add_le_add (atypical_weight _ hd) (largeError_weight ht))) (rounded_mass _ _ _ _)
end Scales
end
end CollatzVisits

end CylinderBounds

section CylinderScale

/-
# Exponential scale of the number of occupied ternary classes

The main exponent is (4/3) log 4 − log 3. At precision k,
take a time close to 4k/3 and a small linear tolerance.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def exponent := 4/3*log 4 - log 3

def dimension := exponent / log 3

def widthAt (u k : ℕ) := k/u + 3

def timeAt (u k : ℕ) := (4*k+2*widthAt u k)/3

def supportAt (u k : ℕ) := carrier k (timeAt u k)

lemma widthAt_pos (u k : ℕ) : 0 < widthAt u k := Nat.zero_lt_succ _

lemma timeAt_bounds (u k : ℕ) :
    4*k+widthAt u k ≤ 3*timeAt u k ∧ 3*timeAt u k ≤ 4*k+3*widthAt u k := by
  have hd : 3 ≤ widthAt u k := Nat.le_add_left _ _
  unfold timeAt
  omega

lemma timeAt_ge (u k : ℕ) : k ≤ timeAt u k := by have := (timeAt_bounds u k).1;omega

lemma widthAt_le {u k : ℕ} (h : 3*u ≤ k) : widthAt u k * u ≤ 2*k := by
  unfold widthAt
  rw [add_mul]
  have := Nat.div_mul_le_self k u
  omega

lemma widthAt_ge {u : ℕ} (hu : 0 < u) (k : ℕ) : k ≤ widthAt u k * u := by
  have hh := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (k/u))
  unfold widthAt
  rw [Nat.succ_mul] at hh
  rw [add_mul]
  omega

lemma timeAt_le {u k : ℕ} (hu : 0 < u) (hk : 3*u ≤ k) : timeAt u k ≤ 4*k := by
  have h1 := (timeAt_bounds u k).2
  have h2 := (Nat.le_mul_of_pos_right _ hu).trans (widthAt_le hk)
  omega

lemma scale_error {k t d u : ℕ} (hk : 0 < k) (hd : 0 < d) (ht : t ≤ 4*k)
    (ht' : k ≤ t) (h : k ≤ d*u) :
    3*t/(d:ℝ)^2 + 1/(4*((t:ℝ)+1)) ≤ (12*(u:ℝ)^2+1)/k := by
  have h1 : (t:ℝ) ≤ 4*k := by exact_mod_cast ht
  have h2 : (k:ℝ) ≤ d*u := by exact_mod_cast h
  have h3 : (k:ℝ) ≤ t := by exact_mod_cast ht'
  rw [add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k),
      pow_le_pow_left₀ (Nat.cast_nonneg k) h2 2]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma entropy_pos : 0 < exponent := by
  have hh : 3*log 3 < 4*log 4 := by
    rw [←exp_lt_exp,show (3:ℝ)=(3:ℕ) by norm_num,show (4:ℝ)=(4:ℕ) by norm_num,
      exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
    norm_num
  unfold exponent
  linarith

lemma dimension_bounds : 0 < dimension ∧ dimension < 1 := by
  have hp : 0 < log 3 := log_pos (by norm_num)
  refine ⟨div_pos entropy_pos hp, (div_lt_one hp).mpr ?_⟩
  have hh : 4*log 4 < 6*log 3 := by
    rw [←exp_lt_exp,show (4:ℝ)=(4:ℕ) by norm_num,show (6:ℝ)=(6:ℕ) by norm_num,
      exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
    norm_num
  unfold exponent
  linarith

lemma scale_support {u k : ℕ} (hu : 0 < u) (hk : 3*u ≤ k) :
    (supportAt u k).card ≤ exp ((exponent+2*log 4/u)*k) := by
  let d := widthAt u k
  let t := timeAt u k
  have hh : (carrier k t).card * (3:ℝ)^k ≤ 4^t := by exact_mod_cast carrier_count k t
  have h1 : 3*(t:ℝ) ≤ 4*k + 3*d := by exact_mod_cast (timeAt_bounds u k).2
  have h2 : (d:ℝ)*u ≤ 2*k := by exact_mod_cast widthAt_le hk
  have hu' : 0 < (u:ℝ) := by positivity
  have h3 : (t:ℝ) ≤ 4/3*k+2*k/u := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hu']
    linarith only [mul_le_mul_of_nonneg_right h1 hu'.le,h2]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<3^k)).mpr hh |>.trans
  rw [←exp_log (by positivity : (0:ℝ)<(4:ℝ)^t/(3:ℝ)^k),
    log_div (by positivity) (by positivity),log_pow,log_pow,exp_le_exp]
  unfold exponent
  simp only [div_eq_mul_inv] at h3 ⊢
  linarith only [mul_le_mul_of_nonneg_right h3 (log_pos (by norm_num : (1:ℝ)<4)).le]

lemma scale_weight {u k : ℕ} (hu : 0 < u) (hk : 3*u ≤ k) :
    1 - (12*(u:ℝ)^2+1)/k ≤ law (cylinder k (supportAt u k)) := by
  obtain ⟨h1,h2⟩ := timeAt_bounds u k
  have hh := scale_error (by omega : 0 < k) (widthAt_pos u k)
    (timeAt_le hu hk) (timeAt_ge u k) (widthAt_ge hu k)
  apply le_trans _ (carrier_law h1 h2 (widthAt_pos u k))
  linarith only [hh,show 0 ≤ 1/(4*((timeAt u k:ℝ)+1)) by positivity]
end Scales
end
end CollatzVisits

end CylinderScale

section CylinderEntropy

/-
# The threshold for capturing ternary mass

The concentration exponent is defined using covering by arbitrary
sets of residues. The number of residue classes can grow with k.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma scale_rate {u k : ℕ} (hu : 0 < u) (hk : 3*u ≤ k) :
    (3:ℝ)^(k+2*widthAt u k)/4^(timeAt u k) ≤ exp ((4*log 3/u-exponent)*k) := by
  let t := timeAt u k
  let d := widthAt u k
  have h1 : 4*(k:ℝ)+d ≤ 3*t := by exact_mod_cast (timeAt_bounds u k).1
  have h2 : (d:ℝ)*u ≤ 2*k := by exact_mod_cast widthAt_le hk
  have h3 : (d:ℝ) ≤ 2*k/u := (le_div_iff₀ (by positivity)).mpr h2
  have h4 : 4/3*(k:ℝ) ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  rw [←exp_log (by positivity : (0:ℝ)<(3:ℝ)^(k+2*d)/4^t),log_div (by positivity)
    (by positivity),log_pow,log_pow,exp_le_exp]
  push_cast
  unfold exponent
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith only [mul_le_mul_of_nonneg_right h3 (log_pos (by norm_num : (1:ℝ)<3)).le,
    mul_le_mul_of_nonneg_right h4 (log_pos (by norm_num : (1:ℝ)<4)).le]

lemma scale_law {u k : ℕ} (hu : 0 < u) (hk : 3*u ≤ k)
    {A : Finset ℕ} {L : ℝ} (hA : (A.card:ℝ) ≤ exp (L*k)) :
    law (cylinder k A) ≤ (12*(u:ℝ)^2+1)/k +
      100*((k:ℝ)^3*(exp (L+4*log 3/u-exponent))^k) := by
  let t := timeAt u k
  let d := widthAt u k
  obtain ⟨h1,h2⟩ := timeAt_bounds u k
  have hh := scale_error (by omega : 0 < k) (widthAt_pos u k)
    (timeAt_le hu hk) (timeAt_ge u k) (widthAt_ge hu k)
  apply (cylinder_law_bound h1 h2 (widthAt_pos u k) A).trans
  apply add_le_add hh
  have ht : (t:ℝ) ≤ 4*k := by exact_mod_cast timeAt_le hu hk
  have ht1 : (t:ℝ)+1 ≤ 5*k := by
    have hv : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1≤k)
    linarith
  have h3 := mul_le_mul (mul_le_mul hA ht (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) ht1 2) (by positivity) (by positivity)
  rw [mul_div_assoc]
  apply (mul_le_mul h3 (scale_rate hu hk) (by positivity) (by positivity)).trans
  rw [←exp_nat_mul,show (k:ℝ)*(L+4*log 3/u-exponent)=L*k+(4*log 3/u-exponent)*k by ring,exp_add]
  exact le_of_eq (by ring)

lemma law_probability {P : ℕ → Prop} {k : ℕ} (hP : Tri k P) :
    0 ≤ law P ∧ law P ≤ 1 := by
  constructor
  · apply ge_of_tendsto (law_limit hP)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    exact div_nonneg (share_nonneg hP r) (density_nonneg r)
  apply le_of_tendsto (law_limit hP)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  exact (div_le_one (density_pos hr)).mpr (share_total hP _)

lemma reciprocal_error (u : ℕ) :
    Tendsto (fun k : ℕ ↦ (12*(u:ℝ)^2+1)/k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma small_overhead {c : ℝ} (hc : 0 < c) :
    ∃ u : ℕ, 0 < u ∧ 4*log 3/u < c ∧ 2*log 4/u < c := by
  have hh (d : ℝ) : Tendsto (fun u : ℕ ↦ d/u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact ((eventually_gt_atTop 0).and (((hh (4*log 3)).eventually (gt_mem_nhds hc)).and
    ((hh (2*log 4)).eventually (gt_mem_nhds hc)))).exists

theorem capture_above {L : ℝ} (hL : exponent < L) :
    ∃ A : ℕ → Finset ℕ, (∀ k, A k ⊆ range (3^k)) ∧
      (∀ᶠ k in atTop, ((A k).card:ℝ) ≤ exp (L*k)) ∧
      Tendsto (fun k ↦ law (cylinder k (A k))) atTop (𝓝 1) := by
  obtain ⟨u,hu,_,h4⟩ := small_overhead (sub_pos.mpr hL)
  refine ⟨supportAt u,fun _ ↦ carrier_range _ _,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (3*u)] with k hk
    exact (scale_support hu hk).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hh := (reciprocal_error u).const_sub 1
  rw [sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (3*u)] with k hk
    exact scale_weight hu hk
  exact Eventually.of_forall fun _ ↦ (law_probability (cylinder_tri _ _)).2

theorem vanish_below {L : ℝ} (hL : L < exponent) {A : ℕ → Finset ℕ}
    (hA : ∀ᶠ k in atTop, ((A k).card:ℝ) ≤ exp (L*k)) :
    Tendsto (fun k ↦ law (cylinder k (A k))) atTop (𝓝 0) := by
  obtain ⟨u,hu,h3,_⟩ := small_overhead (sub_pos.mpr hL)
  have ht : exp (L+4*log 3/u-exponent) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hh := (reciprocal_error u).add
    ((tendsto_pow_const_mul_const_pow_of_lt_one 3 (exp_pos _).le ht).const_mul 100)
  rw [mul_zero,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ ↦ (law_probability (cylinder_tri _ _)).1
  filter_upwards [eventually_ge_atTop (3*u),hA] with _ hk ha
  exact scale_law hu hk ha

end Scales
end
end CollatzVisits

end CylinderEntropy

section SpotLaw

/-
# The mass of a ternary set is the sum of its cell probabilities
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def cellMass (k a : ℕ) := law (cylinder k {a})

def jointSpot (r : ℝ) (k : ℕ) (A : Finset ℕ) := fun y ↦ past r y ∧ cylinder k A y

lemma cell_count (r : ℝ) (k N : ℕ) (A : Finset ℕ) :
    hits (jointSpot r k A) N = ∑ a ∈ A, hits (jointSpot r k {a}) N := by
  simp_rw [count_expand]
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro y _
  by_cases h : past r y
  · simp [jointSpot,cylinder,h]
  simp [jointSpot,h]

lemma cell_sum (k : ℕ) (A : Finset ℕ) :
    law (cylinder k A) = ∑ a ∈ A, cellMass k a := by
  have hh := tendsto_finsetSum A (fun a _ ↦ law_limit (cylinder_tri k {a}))
  unfold cellMass
  apply tendsto_nhds_unique (law_limit (cylinder_tri k A))
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have ht := tendsto_finsetSum A (fun a _ ↦ fraction_limit (cylinder_tri k {a}) hr)
  apply tendsto_nhds_unique ht
  apply (fraction_limit (cylinder_tri k A) hr).congr'
  refine Eventually.of_forall (fun N ↦ ?_)
  change (hits (jointSpot r k A) N:ℝ)/hits (past r) N =
    ∑ a ∈ A, (hits (jointSpot r k {a}) N:ℝ)/hits (past r) N
  rw [cell_count,←sum_div,Nat.cast_sum]

lemma full_cells (k : ℕ) : law (cylinder k (range (3^k))) = 1 := by
  have h : cylinder k (range (3^k)) = fun _ ↦ True := by
    funext y
    exact propext (iff_true_intro (mem_range.mpr (Nat.mod_lt _ (by positivity))))
  rw [h,law_one]

lemma cell_nonnegative (k a : ℕ) : 0 ≤ cellMass k a :=
  (law_probability (cylinder_tri _ _)).1

lemma cell_mono {A B : Finset ℕ} {k : ℕ} (h : A ⊆ B) :
    law (cylinder k A) ≤ law (cylinder k B) := by
  rw [cell_sum,cell_sum]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ cell_nonnegative _ _)

lemma cell_union (k : ℕ) (A B : Finset ℕ) :
    law (cylinder k (A ∪ B)) ≤ law (cylinder k A) + law (cylinder k B) := by
  simp only [cell_sum]
  have hh : 0 ≤ ∑ a ∈ A ∩ B, cellMass k a := sum_nonneg fun _ _ ↦ cell_nonnegative _ _
  exact (le_add_of_nonneg_right hh).trans_eq sum_union_inter

def thick (L : ℝ) (k : ℕ) :=
  (range (3^k)).filter fun a ↦ exp (-(L*k)) ≤ cellMass k a

def thin (L : ℝ) (k : ℕ) :=
  (range (3^k)).filter fun a ↦ cellMass k a ≤ exp (-(L*k))

lemma thick_card (L : ℝ) (k : ℕ) :
    ((thick L k).card:ℝ) ≤ exp (L*k) := by
  have h0 := (law_probability (cylinder_tri k (thick L k))).2
  rw [cell_sum] at h0
  have h1 : ((thick L k).card:ℝ)*exp (-(L*k)) ≤ 1 := by
    apply le_trans _ h0
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun _ ha ↦ (mem_filter.mp ha).2)
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at h1
  exact h1

lemma thin_bound (L : ℝ) (k : ℕ) (A : Finset ℕ) :
    law (cylinder k (thin L k)) ≤ 1 - law (cylinder k A) +
      A.card*exp (-(L*k)) := by
  have h1 : law (cylinder k (thin L k ∩ A)) ≤ A.card*exp (-(L*k)) := by
    rw [cell_sum]
    have h : (thin L k ∩ A).card ≤ A.card := card_le_card inter_subset_right
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (exp_pos _).le)
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun _ ha ↦ (mem_filter.mp (mem_inter.mp ha).1).2)
  have h2 := (law_probability (cylinder_tri k (thin L k ∪ A))).2
  rw [cell_sum] at h1 h2
  rw [cell_sum,cell_sum]
  have h3 : (∑ a ∈ thin L k ∪ A, cellMass k a) + (∑ a ∈ thin L k ∩ A, cellMass k a) =
      (∑ a ∈ thin L k, cellMass k a) + ∑ a ∈ A, cellMass k a := sum_union_inter
  linarith
end Scales
end
end CollatzVisits

end SpotLaw

section CellLimit

/-
# Limiting dimension in probability

Sample a cell from the limiting high-gain law at precision k. The
negative logarithm of its own mass divided by k log 3 converges in
probability to the concentration dimension.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma thick_zero {L : ℝ} (hL : L < exponent) :
    Tendsto (fun k ↦ law (cylinder k (thick L k))) atTop (𝓝 0) :=
  vanish_below hL (Eventually.of_forall (thick_card L))

lemma thin_zero {L : ℝ} (hL : exponent < L) :
    Tendsto (fun k ↦ law (cylinder k (thin L k))) atTop (𝓝 0) := by
  obtain ⟨M,hm,hg⟩ := exists_between hL
  obtain ⟨A,_,ha,ht⟩ := capture_above hm
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (M-L)).le
    (exp_lt_one_iff.mpr (sub_neg.mpr hg))
  have hh := (ht.const_sub 1).add hu
  rw [sub_self,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ ↦ (law_probability (cylinder_tri _ _)).1
  filter_upwards [ha] with k hk
  apply (thin_bound L k (A k)).trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans
  rw [←exp_add,←exp_nat_mul]
  exact le_of_eq (by congr 1;ring)

def typicalCells (ε : ℝ) (k : ℕ) :=
  (range (3^k)).filter fun a ↦
    (3:ℝ)^(-((dimension+ε)*k)) < cellMass k a ∧
    cellMass k a < (3:ℝ)^(-((dimension-ε)*k))

lemma cell_partition (ε : ℝ) (k : ℕ) :
    1 ≤ law (cylinder k (typicalCells ε k)) +
      (law (cylinder k (thin ((dimension+ε)*log 3) k)) +
       law (cylinder k (thick ((dimension-ε)*log 3) k))) := by
  let A := thin ((dimension+ε)*log 3) k
  let B := thick ((dimension-ε)*log 3) k
  have hu : range (3^k) ⊆ typicalCells ε k ∪ (A ∪ B) := by
    intro a ha
    by_cases h1 : cellMass k a ≤ exp (-((dimension+ε)*log 3*k))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,h1⟩))
    by_cases h2 : exp (-((dimension-ε)*log 3*k)) ≤ cellMass k a
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,h2⟩))
    refine mem_union_left _ (mem_filter.mpr ⟨ha,?_⟩)
    rw [rpow_def_of_pos (by norm_num),rpow_def_of_pos (by norm_num),
      show log 3 * -((dimension+ε)*k) = -((dimension+ε)*log 3*k) by ring,
      show log 3 * -((dimension-ε)*k) = -((dimension-ε)*log 3*k) by ring]
    exact ⟨lt_of_not_ge h1,lt_of_not_ge h2⟩
  rw [←full_cells k]
  exact (cell_mono hu).trans ((cell_union _ _ _).trans (add_le_add le_rfl (cell_union _ _ _)))

theorem cell_dimension {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun k ↦ law (cylinder k (typicalCells ε k))) atTop (𝓝 1) := by
  have hp : 0 < log 3 := log_pos (by norm_num)
  have hn : dimension * log 3 = exponent := div_mul_cancel₀ _ hp.ne'
  have h1 : exponent < (dimension+ε)*log 3 := by nlinarith [mul_pos he hp]
  have h2 : (dimension-ε)*log 3 < exponent := by nlinarith [mul_pos he hp]
  have hh := ((thin_zero h1).add (thick_zero h2)).const_sub 1
  rw [add_zero,sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · exact Eventually.of_forall fun k ↦ sub_le_iff_le_add.mpr (cell_partition ε k)
  exact Eventually.of_forall fun _ ↦ (law_probability (cylinder_tri _ _)).2

theorem ternary_dimension :
    0 < dimension ∧ dimension < 1 ∧
    (∀ ε > 0, Tendsto (fun k ↦ law (cylinder k (typicalCells ε k))) atTop (𝓝 1)) ∧
    (∀ s, dimension < s → ∃ A : ℕ → Finset ℕ, (∀ k, A k ⊆ range (3^k)) ∧
      (∀ᶠ k in atTop, ((A k).card:ℝ) ≤ (3:ℝ)^(s*k)) ∧
      Tendsto (fun k ↦ law (cylinder k (A k))) atTop (𝓝 1)) ∧
    ∀ s, s < dimension → ∀ A : ℕ → Finset ℕ,
      (∀ᶠ k in atTop, ((A k).card:ℝ) ≤ (3:ℝ)^(s*k)) →
      Tendsto (fun k ↦ law (cylinder k (A k))) atTop (𝓝 0) := by
  have hp : 0 < log 3 := log_pos (by norm_num)
  refine ⟨dimension_bounds.1,dimension_bounds.2,fun _ he ↦ cell_dimension he,?_,?_⟩
  · intro s hs
    obtain ⟨A,ha,hb,hc⟩ := capture_above ((div_lt_iff₀ hp).mp hs)
    refine ⟨A,ha,?_,hc⟩
    filter_upwards [hb] with k hk
    rwa [rpow_def_of_pos (by norm_num),←mul_assoc,mul_comm (log 3)]
  intro s hs A ha
  apply vanish_below ((lt_div_iff₀ hp).mp hs)
  filter_upwards [ha] with k hk
  rwa [rpow_def_of_pos (by norm_num),←mul_assoc,mul_comm (log 3)] at hk
end Scales
end
end CollatzVisits

end CellLimit
