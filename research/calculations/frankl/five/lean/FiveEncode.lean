import FiveBoard
import FiveLabels
import FiveRoots

/-!
# The coded set of proper deficits

Each nonempty deficit has a unique row code. Point sums become sums over
the initial segment of labels. Intersections and removals of points
commute with coding.
-/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D y z : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {p : n} {i l u : ℕ}

def codes (f : n → ℕ) (Y : Finset (Finset n)) := (Rest Y).image (code f)

lemma rest_mem : y ∈ Rest Y ↔ y ∈ Y ∧ y.Nonempty := by
  rw [Rest,mem_erase,nonempty_iff_ne_empty,and_comm]

lemma code_row (hy : y ∈ Rest Y) (f : n → ℕ) : code f y ∈ codes f Y :=
  mem_image_of_mem _ hy

lemma rest_sub (v : Valid x Y U D h) (hy : y ∈ Rest Y) : y ⊆ x :=
  v.rows _ (rest_mem.mp hy).1

lemma Label.inject (lab : Label s x U h f) (v : Valid x Y U D h) :
    Set.InjOn (code f) ↑(Rest Y) :=
  fun _ hy _ hz => lab.inj.inj (rest_sub v hy) (rest_sub v hz)

lemma Label.board (lab : Label s x U h f) (v : Valid x Y U D h) : Board s (codes f Y) where
  limit := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact lab.row_lt (rest_sub v hy)
  pos := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact code_ne (rest_mem.mp hy).2 f
  meet := by
    intro a ha b hb nz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    rw [←lab.inj.inter (rest_sub v hy) (rest_sub v hz)] at nz ⊢
    apply code_row
    refine rest_mem.mpr ⟨v.meet _ (rest_mem.mp hy).1 _ (rest_mem.mp hz).1,
      nonempty_iff_ne_empty.mpr ?_⟩
    intro e
    exact nz (by rw [e,code_zero])

lemma Label.admitted (lab : Label s x U h f) (v : Valid x Y U D h) :
    ∀ a ∈ codes f Y, s.compat a = true := by
  intro a ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  exact lab.compat v (rest_mem.mp hy).1

lemma Label.no_root (lab : Label s x U h f) (v : Valid x Y U D h) (nr : roots x Y = ∅) :
    EmptyCommon s (codes f Y) := by
  intro i hi
  obtain ⟨p,px,rfl⟩ := lab.onto hi
  have hn : p ∉ roots x Y := by simp [nr]
  obtain ⟨y,hy,ne,py⟩ := point_visible hn px
  exact ⟨_,code_row (rest_mem.mpr ⟨hy,ne⟩) f,by
    simp [←Bool.not_eq_true,lab.inj.at_point (v.rows _ hy) px,py]⟩

lemma Label.points (lab : Label s x U h f) (g : ℕ → ℚ) :
    (∑ i ∈ range s.d, g i) = ∑ p ∈ x, g (f p) := by
  rw [←lab.range_eq,sum_image lab.inj]

lemma Label.sum_points (lab : Label s x U h f) (g : ℕ → ℕ) :
    (plus s.d g : ℚ) = ∑ p ∈ x, (g (f p) : ℚ) := by
  rw [plus_rat,lab.points]

lemma Label.sum_rows (lab : Label s x U h f) (v : Valid x Y U D h) (g : ℕ → ℚ) :
    (∑ i ∈ codes f Y, g i) = ∑ y ∈ Rest Y, g (code f y) := by
  rw [codes,sum_image (lab.inject v)]

lemma Label.known (_lab : Label s x U h f) (_v : Valid x Y U D h)
    (a : View (codes f Y) l u) (li : l.testBit i = true) :
    ∃ y ∈ Rest Y, i = code f y := by
  obtain ⟨y,hy,e⟩ := mem_image.mp (a.yes _ li)
  exact ⟨y,hy,e.symm⟩

lemma Label.known_mem (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (sy : y ⊆ x) (li : l.testBit (code f y) = true) : y ∈ Rest Y := by
  obtain ⟨z,hz,e⟩ := mem_image.mp (a.yes _ li)
  exact lab.inj.inj (rest_sub v hz) sy e ▸ hz

lemma Label.bit_row (lab : Label s x U h f) (px : p ∈ x) (sy : y ⊆ x) :
    code f y = bit (f p) ↔ y = {p} := by
  rw [←code_singleton]
  exact ⟨lab.inj.inj sy (singleton_subset_iff.mpr px),congrArg _⟩

lemma Label.role (lab : Label s x U h f) (px : p ∈ x) :
    s.cost (f p) = coeff x.card U.card (U.image h).card
      (if p ∈ U then 1 else if p ∈ U.image h then 2 else 0) := by
  simp only [Shape.cost,lab.d,lab.k,lab.j,lab.sub _ px,lab.high _ px]
  by_cases pu : f p < s.k
  · simp [pu]
  simp [pu,le_of_not_gt pu]

lemma Label.role_alpha (lab : Label s x U h f) (px : p ∈ x) :
    (s.cost (f p) : ℚ) = 60 * alpha x U ∅ h p := by
  rw [lab.role px,alpha,if_pos rfl]
  ring

lemma Label.visited (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) (he : l &&& s.axis (f p) ≠ 0) : SeenIn Y p := by
  obtain ⟨i,hi⟩ := (nonzero_iff _).mp he
  rw [Nat.testBit_and,Bool.and_eq_true,Shape.axis_iff] at hi
  obtain ⟨y,hy,e⟩ := lab.known v a hi.1
  rw [e] at hi
  exact ⟨y,(rest_mem.mp hy).1,(lab.inj.at_point (rest_sub v hy) px).mp hi.2.2⟩

lemma Label.covers (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (hy : y ∈ Rest Y) (py : p ∈ y)
    (byDesc : blk u (code f y) (f p) = true) :
    ∀ z ∈ Y, z.Nonempty → z ⊆ y → p ∈ z := by
  intro z hz ne zy
  by_contra np
  have sy := rest_sub v hy
  have sz := v.rows _ hz
  have sub : z ⊆ y.erase p := by
    intro q hq
    exact mem_erase.mpr ⟨fun e => np (e ▸ hq),zy hq⟩
  rw [blk,beq_iff_eq,←lab.inj.erase sy py] at byDesc
  refine test_ne_zero (i:=code f z) ?_ byDesc
  rw [Nat.testBit_and,Bool.and_eq_true,down_iff]
  exact ⟨a.maybe _ (code_row (rest_mem.mpr ⟨hz,ne⟩) _),code_ne ne _,
    (lab.inj.sub sz ((erase_subset _ _).trans sy)).mpr sub⟩

lemma Label.unblocked (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (hy : y ∈ Rest Y) (e : InputAt Y p y) :
    blk l (code f y) (f p) = true := by
  have sy := rest_sub v hy
  rw [blk,beq_iff_eq,←lab.inj.erase sy e.1]
  by_contra nz
  obtain ⟨i,hi⟩ := (nonzero_iff _).mp nz
  rw [Nat.testBit_and,Bool.and_eq_true,down_iff] at hi
  obtain ⟨z,hz,rfl⟩ := lab.known v a hi.1
  have sub := (lab.inj.sub (rest_sub v hz) ((erase_subset _ _).trans sy)).mp hi.2.2
  exact notMem_erase _ _ (sub (e.2.2 _ (rest_mem.mp hz).1 (rest_mem.mp hz).2
    (sub.trans (erase_subset _ _))))

end
end FranklFive.M
