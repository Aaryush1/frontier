import Removal
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]

def edgeM (c : Net I) (a h : Col) : Matrix I I ℂ :=
  Matrix.of (fun p r => if r=p then 0 else c.w (p,a) (r,h))

def minorM (c : Net I) (h : Col) : Matrix I I ℂ :=
  Matrix.of (fun r q => if r=q then 0 else c.wick (textAt ((univ.erase q).erase r) (solid h)))

variable {c : Net I} {p q : I}

lemma diagonal_entry (hc : Exact c) (he : Even (Fintype.card I)) (p : I) (a h : Col) :
    (edgeM c a h * minorM c h) p p = if a=h then 1 else 0 := by
  have h₀ := singleton_pure (exact_base hc p) (odd_erase he p) a h
  simp only [pureVal,response,rows,Multiset.map_singleton] at h₀
  rw [← Multiset.cons_zero (p,a),row_sum] at h₀
  rw [← h₀,Matrix.mul_apply,← sum_erase_add _ _ (mem_univ p)]
  simp only [edgeM,minorM,Matrix.of_apply,if_true,zero_mul,add_zero]
  apply sum_congr rfl
  intro r hr
  have hrp := (mem_erase.mp hr).1
  rw [if_neg hrp,if_neg hrp,empty_rows]

lemma fill_vertex {r : I} (hr : r ∈ (univ.erase p).erase q)
    (hne : q ≠ p) (h : Col) :
    mom c (((univ.erase p).erase q).erase r) {(p,h)} (solid h) =
      c.wick (textAt ((univ.erase q).erase r) (solid h)) := by
  obtain ⟨hrq,hp⟩ := mem_erase.mp hr
  have hrp := (mem_erase.mp hp).1
  let S := ((univ.erase p).erase q).erase r
  have eq : (univ.erase q).erase r = insert p S := by
    ext i
    by_cases e : i=p
    · simp [e,hne.symm,hrp.symm]
    simp [S,e]
  have np : p ∉ S := by simp [S]
  rw [mom,one_row,eq,textAt_ins S np]
  rfl

lemma off_entry (hc : Exact c) (he : Even (Fintype.card I)) (hne : q ≠ p) (a h : Col) :
    (edgeM c a h * minorM c h) p q = 0 := by
  have hz := omission (notMem_erase q (univ.erase p)) (base2 hc hne) (odd2 he hne) h
    (a ::ₘ h ::ₘ 0) (by simp)
  simp only [response,rows,Multiset.map_cons,Multiset.map_zero] at hz
  rw [row_sum] at hz
  rw [Matrix.mul_apply,← sum_erase_add _ _ (mem_univ p),
    ← sum_erase_add _ _ (show q ∈ univ.erase p by simp [hne])]
  have z : edgeM c a h p p = 0 := if_pos rfl
  have z' : minorM c h q q = 0 := if_pos rfl
  rw [z,zero_mul,z',mul_zero,add_zero,add_zero,← hz]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hrq,hp⟩ := mem_erase.mp hr
  have hrp := (mem_erase.mp hp).1
  simp only [edgeM,minorM,Matrix.of_apply,if_neg hrp,if_neg hrq]
  rw [Multiset.cons_zero,fill_vertex hr hne]

lemma edge_minor (hc : Exact c) (he : Even (Fintype.card I)) (a h : Col) :
    edgeM c a h * minorM c h = if a=h then 1 else 0 := by
  ext p q
  by_cases e : q=p
  · subst q
    rw [diagonal_entry hc he]
    split <;> simp
  rw [off_entry hc he e]
  split <;> simp [Ne.symm e]

def Diagonal (c : Net I) : Prop :=
  ∀ ⦃p q : I⦄ ⦃a b : Col⦄, p ≠ q → a ≠ b → c.w (p,a) (q,b) = 0

lemma diagonal (hc : Exact c) (he : Even (Fintype.card I)) : Diagonal c := by
  intro p q a h hn hne
  have id := edge_minor hc he h h
  rw [if_pos rfl] at id
  have id' := mul_eq_one_comm.mp id
  have nil := edge_minor hc he a h
  rw [if_neg hne] at nil
  have e : edgeM c a h = 0 := by
    calc
      _ = edgeM c a h * (minorM c h * edgeM c h h) := by rw [id',mul_one]
      _ = 0 := by rw [← mul_assoc,nil,zero_mul]
  have v := congrArg (fun M : Matrix I I ℂ => M p q) e
  simpa [edgeM,hn.symm] using v
end
end OpenProblemsAttempt.KG

