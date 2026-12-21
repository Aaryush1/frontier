import PointPost

/-!
# The mean posterior output

Combine the four cross-unions with weight one each and the original union
with weight three. This single distribution increases all the marginals
by a quantified amount and obeys a useful form of Gibbs' inequality.
-/
open Real Finset FranklEntropy YangZhangCore
namespace FranklPoint

noncomputable def liftProb (p : ℝ) := (12*p-5*p^2)/7

structure Output {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (P Q : Finset α → ℝ) : Prop where
  prob : IsProbDist F Q
  marginal : ∀ i, liftProb (∑ x ∈ F.filter (i ∈ ·), P x) ≤ ∑ x ∈ F.filter (i ∈ ·), Q x
  cost : ∀ g : Finset α → ℝ, (∀ x ∈ F, 0 < g x) →
    entropy F P + ∑ x ∈ F, Q x * log (g x) ≤ log (∑ x ∈ F, g x)

private noncomputable def blend {α : Type*} (a b c d e : α → ℝ) (x : α) :=
  (a x + b x + c x + d x + 3 * e x)/7

private lemma blend_prob {α : Type*} (F : Finset α)
    (a b c d e : α → ℝ) (ha : IsProbDist F a) (hb : IsProbDist F b)
    (hc : IsProbDist F c) (hd : IsProbDist F d) (he : IsProbDist F e) :
    IsProbDist F (blend a b c d e) := by
  constructor
  · intro x hx
    unfold blend
    linarith only [ha.1 x hx,hb.1 x hx,hc.1 x hx,hd.1 x hx,he.1 x hx]
  · simp only [blend, ← sum_div, sum_add_distrib, ← mul_sum, ha.2,hb.2,hc.2,hd.2,he.2]
    norm_num

private lemma blend_sum {α : Type*} (F : Finset α) (a b c d e g : α → ℝ) :
    7 * (∑ x ∈ F, blend a b c d e x * g x) =
    (∑ x ∈ F, a x * g x) + (∑ x ∈ F, b x * g x) +
    (∑ x ∈ F, c x * g x) + (∑ x ∈ F, d x * g x) +
      3 * (∑ x ∈ F, e x * g x) := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold blend
  ring

private lemma blend_cost {α : Type*} (F : Finset α) (hF : F.Nonempty)
    (a b c d e : α → ℝ) (ha : IsProbDist F a) (hb : IsProbDist F b)
    (hc : IsProbDist F c) (hd : IsProbDist F d) (he : IsProbDist F e)
    (L : ℝ) (hl : 7 * L ≤ entropy F a + entropy F b + entropy F c + entropy F d + 3*entropy F e)
    (g : α → ℝ) (hg : ∀ x ∈ F, 0 < g x) :
    L + ∑ x ∈ F, blend a b c d e x * log (g x) ≤ log (∑ x ∈ F, g x) := by
  have hh (w) (hw : IsProbDist F w) := gibbs_variational F w g hw
    (fun x hx => (hg _ hx).le) (sum_pos hg hF) (fun x hx _ => hg _ hx)
  linarith only [blend_sum F a b c d e (fun x => log (g x)), hl, hh a ha,
    hh b hb, hh c hc, hh d hd, hh e he]

variable {n : ℕ}
private abbrev Row (n : ℕ) := Finset (Fin n)

theorem posterior_output (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (huc : IsUnionClosed F) (hne : F.Nonempty)
    (hl : let S := suppXYG F ×ˢ suppXYG F
          let μ := resampledDist F P L
          7*entropy F P ≤ rvEntropy S μ (fun p => p.1.1 ∪ p.2.1) +
          rvEntropy S μ (fun p => p.1.1 ∪ p.2.2.1) +
          rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.1) +
          rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.2.1) +
          3 * rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1)) :
    ∃ Q, Output F P Q := by
  let S := suppXYG F ×ˢ suppXYG F
  let μ := resampledDist F P L
  have hw := isProbDist_resampledDist F P hp L
  have h1 (p) (hs : p ∈ S) : p.1.1 ∈ F := (mem_product.mp (mem_product.mp hs).1).1
  have h2 (p) (hs : p ∈ S) : p.1.2.1 ∈ F :=
    (mem_product.mp (mem_product.mp (mem_product.mp hs).1).2).1
  have h3 (p) (hs : p ∈ S) : p.2.1 ∈ F := (mem_product.mp (mem_product.mp hs).2).1
  have h4 (p) (hs : p ∈ S) : p.2.2.1 ∈ F :=
    (mem_product.mp (mem_product.mp (mem_product.mp hs).2).2).1
  let push (X Y : SpaceXYG n × SpaceXYG n → Row n) := pushforward S μ (fun p => X p ∪ Y p)
  have pack (X Y : SpaceXYG n × SpaceXYG n → Row n)
      (hx : ∀ p ∈ S, X p ∈ F) (hy : ∀ p ∈ S, Y p ∈ F) :
      IsProbDist F (push X Y) ∧
      rvEntropy S μ (fun p => X p ∪ Y p) = entropy F (push X Y) ∧
      ∀ i, (∑ x ∈ F, push X Y x * miss i x) =
        (∑ p ∈ S, μ p * (miss i (X p) * miss i (Y p))) := by
    have hh (p) (hs : p ∈ S) (_ : μ p ≠ 0) : X p ∪ Y p ∈ F :=
      huc _ (hx p hs) _ (hy p hs)
    refine ⟨isProbDist_pushforward S F μ _ hw hh, ?_, ?_⟩
    · apply rvEntropy_eq_of_subset
      intro x hx'
      obtain ⟨p, hs, rfl⟩ := mem_image.mp hx'
      exact huc _ (hx p hs) _ (hy p hs)
    · intro i
      simp_rw [← miss_union]
      exact sum_pushforward_mul S F μ _ (miss i) hh
  obtain ⟨ha, hea, hma⟩ := pack _ _ h1 h3
  obtain ⟨hb, heb, hmb⟩ := pack _ _ h1 h4
  obtain ⟨hc, hec, hmc⟩ := pack _ _ h2 h3
  obtain ⟨hd, hed, hmd⟩ := pack _ _ h2 h4
  obtain ⟨he, hee, hme⟩ := pack _ _ h1 h2
  have hq := blend_prob F _ _ _ _ _ ha hb hc hd he
  refine ⟨_, hq, ?_, ?_⟩
  · intro i
    have hs := blend_sum F (push (fun p => p.1.1) (fun p => p.2.1))
      (push (fun p => p.1.1) (fun p => p.2.2.1)) (push (fun p => p.1.2.1) (fun p => p.2.1))
      (push (fun p => p.1.2.1) (fun p => p.2.2.1))
      (push (fun p => p.1.1) (fun p => p.1.2.1)) (miss i)
    have hm := cross_moment F P hp L i
    dsimp only at hm
    simp only [add_mul, mul_add, sum_add_distrib] at hm
    unfold liftProb
    have hz := mass_pair F P hp L i
    have hh := miss_mass F _ hq i
    rw [hma, hmb, hmc, hmd, hme, hh] at hs
    linarith only [hm,hz,hs]
  · dsimp only at hl
    rw [hea, heb, hec, hed, hee] at hl
    exact blend_cost F hne _ _ _ _ _ ha hb hc hd he _ hl

end FranklPoint
#print axioms FranklPoint.posterior_output
