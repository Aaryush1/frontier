import LatticeCycles
/-!
# Cycle rates

Every nontrivial cycle gives a positive rate. Rates away from zero come
from a finite set of periods, hence there is a largest rate if any exist.
-/
open CollatzVisits Finset Real
open scoped Classical
namespace CollatzLattice
noncomputable section

def Mean (a : ℝ) : Prop :=
  ∃ y p : ℕ, 2 < y ∧ 0 < p ∧ T^[p] y = y ∧ cost p y = p*a

def ratePair (b : ℕ × ℕ) : ℝ := log (2^b.1 / 3^b.2) / b.1

lemma cost_rate {a : ℝ} (y p : ℕ) (hy : 2 < y) (hp : 0 < p) (he : T^[p] y = y) :
      cost p y = p*a ↔ ratePair (p,odds p y) = a := by
    have hh : 0 < y := by omega
    have hscale := scale_eq hh p
    rw [he,code_card,mul_right_comm (3^_) _ (exp _)] at hscale
    have hv := mul_right_cancel₀ (by positivity : (y:ℝ) ≠ 0) hscale
    have hw : (2:ℝ)^p / 3^(odds p y) = exp (cost p y) :=
      (div_eq_iff (by positivity)).mpr (hv.trans (mul_comm _ _))
    change _ ↔ log (2^p / 3^(odds p y)) / p = a
    rw [hw,log_exp,div_eq_iff (by positivity),mul_comm a]

lemma mean_iff (a : ℝ) :
    Mean a ↔ ∃ y p : ℕ, 2 < y ∧ 0 < p ∧ T^[p] y = y ∧ ratePair (p,odds p y) = a := by
  constructor
  · rintro ⟨y,p,hy,hp,he,hc⟩
    exact ⟨y,p,hy,hp,he,(cost_rate y p hy hp he).mp hc⟩
  rintro ⟨y,p,hy,hp,he,hc⟩
  exact ⟨y,p,hy,hp,he,(cost_rate y p hy hp he).mpr hc⟩

lemma Mean.pos {a : ℝ} (ha : Mean a) : 0 < a := by
  obtain ⟨y,p,hy,hp,he,hc⟩ := ha
  have ht := cost_loop_pos (by omega) hp he
  rw [hc] at ht
  exact pos_of_mul_pos_right ht (by positivity)

lemma best_period {y : ℕ} (h : OnLoop y) :
    ∃ p : ℕ, 0 < p ∧ T^[p] y = y ∧ Set.InjOn (fun i ↦ T^[i] y) ↑(range p) := by
  unfold OnLoop at h
  let p := Nat.find h
  obtain ⟨hp,he⟩ := Nat.find_spec h
  refine ⟨p,hp,he,?_⟩
  by_contra hne
  obtain ⟨i,j,hij,hjp,heq⟩ := repeats hne
  have ht := congrArg (T^[p-j]) heq
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.sub_add_cancel hjp.le,he] at ht
  exact (Nat.find_min h (show p-j+i < p by omega)) ⟨by omega,ht⟩

lemma equal_period_rate {y p d : ℕ} (hp : 0 < p) (he : T^[p] y = y)
    (hd : T^[d] y = y) {a : ℝ} (hc : cost p y = p*a) : cost d y = d*a := by
  have hu := cost_blocks he d
  rw [mul_comm,cost_blocks hd,hc,mul_left_comm] at hu
  exact mul_left_cancel₀ (by positivity : (p:ℝ) ≠ 0) hu

lemma period_cap {y p : ℕ} (hy : 2 < y) (hp : 0 < p) (he : T^[p] y = y)
    {a δ : ℝ} (hc : cost p y = p*a) (ha : δ < a) {N : ℕ} (hN : 133 < N*δ) :
    ∃ d : ℕ, 0 < d ∧ d < N ∧ T^[d] y = y ∧ cost d y = d*a := by
  obtain ⟨d,hd,hf,hi⟩ := best_period (y:=y) ⟨p,hp,he⟩
  have hv := equal_period_rate hp he hf hc
  refine ⟨d,hd,?_,hf,hv⟩
  by_contra! hn
  have hl := mul_le_mul (show (N:ℝ) ≤ d by exact_mod_cast hn) ha.le
    (by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) N) h.le])
    (Nat.cast_nonneg _)
  linarith [cost_simple (by omega) hi]

theorem finite_above {δ : ℝ} (hδ : 0 < δ) : {a | Mean a ∧ δ < a}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (133 / δ)
  let S := ((range N) ×ˢ (range N)).image ratePair
  apply S.finite_toSet.subset
  rintro a ⟨⟨y,p,hy,hp,he,hc⟩,ha⟩
  obtain ⟨d,hd,hdN,hf,hv⟩ := period_cap hy hp he hc ha ((div_lt_iff₀ hδ).mp hN)
  have ho : odds d y ≤ d := by
    rw [←code_card]
    exact (card_le_card (mem_powerset.mp (code_mem d y))).trans_eq (card_range d)
  have hm := (cost_rate y d hy hd hf).mp hv
  exact mem_image.mpr ⟨_,mem_product.mpr ⟨mem_range.mpr hdN,mem_range.mpr (ho.trans_lt hdN)⟩,hm⟩

theorem top_mean (hl : Nontrivial) :
    ∃ a b : ℝ, Mean a ∧ 0 < b ∧ b < a ∧ ∀ t, Mean t → b < t → t = a := by
  obtain ⟨y,p₀⟩ := hl
  obtain ⟨hy,p,hp,he⟩ := p₀
  let c := cost p y / p
  have hc : Mean c := ⟨y,p,hy,hp,he,by unfold c; field_simp⟩
  have hδ : 0 < c/2 := half_pos hc.pos
  obtain ⟨a,ha,hmax⟩ := Set.exists_max_image _ id (finite_above hδ)
    ⟨c,hc,half_lt_self hc.pos⟩
  change Mean a ∧ c/2 < a at ha
  have hb : (insert (c/2) ({t | Mean t ∧ c/2 < t} ∩ Set.Iio a)).Finite :=
    ((finite_above hδ).inter_of_left _).insert _
  obtain ⟨b,hb',hmax'⟩ := Set.exists_max_image _ id hb ⟨_,Set.mem_insert _ _⟩
  have hba : b < a := by
    rcases hb' with rfl|hb'
    · exact ha.2
    exact hb'.2
  have hcb : c/2 ≤ b := by
    exact hmax' _ (Set.mem_insert _ _)
  refine ⟨a,b,ha.1,hδ.trans_le hcb,hba,?_⟩
  intro t ht hbt
  have htm : t ∈ {t | Mean t ∧ c/2 < t} := ⟨ht,hcb.trans_lt hbt⟩
  rcases lt_trichotomy t a with h|h|h
  · exact False.elim (hbt.not_ge (hmax' _ (Set.mem_insert_of_mem _ ⟨htm,h⟩)))
  · exact h
  exact False.elim (h.not_ge (hmax _ htm))

end
end CollatzLattice
