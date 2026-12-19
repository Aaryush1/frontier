import FormalConjectures.ErdosProblems.«18»
/-!
# Short sums of distinct divisors of factorials

Howe, Huffman, Kohlmeyer and Kruer obtained a polylogarithmic bound
using shifted divisor digits, lifting and a factorial radix. See
https://github.com/Ghuffy1/erdos18-harmonic-shifts/tree/4b2ed2d07693602fa3b87fb5aa72fe16933f98af .
The public outline of Open Math Agents' Erdos18.erdos_18c gives a
fifth-power refinement using branching levels in binary tries. This
independent implementation counts switchable sets of bits directly,
with a union/intersection induction on the highest bit. It uses
primorials, greedy halving and a two-sided interval decomposition.
-/

open Filter Asymptotics Erdos18
open Finset
namespace OpenProblemsAttempt
noncomputable section


/-- Each bit in I can be switched without disturbing lower bits.
The witness for the switch is allowed to depend on the present value. -/
def Moves (T I : Finset ℕ) : Prop :=
  T.Nonempty ∧ ∀ a ∈ T, ∀ i ∈ I, ∃ b ∈ T, b ≡ a + 2^i [MOD 2^(i+1)]

def Mask (D I : Finset ℕ) : Prop := ∃ T ⊆ D, Moves T I

lemma mod_split {a m : ℕ} (ha : a < m * 2) :
    a = a % m ∨ a = a % m + m := by
  by_cases h : a < m
  · exact .inl (Nat.mod_eq_of_lt h).symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : a - m < m)]
    omega

lemma residue_flip {a b i : ℕ} (h : a ≡ b [MOD 2^i]) :
    a ≡ b [MOD 2^(i+1)] ∨ a + 2^i ≡ b [MOD 2^(i+1)] := by
  rw [pow_succ]
  have hi : 0 < 2^i := by positivity
  have q (z : ℕ) :
      z ≡ z % 2^i [MOD 2^i * 2] ∨ z ≡ z % 2^i + 2^i [MOD 2^i * 2] := by
    have hz := mod_split (Nat.mod_lt z (show 0 < 2^i * 2 by positivity))
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at hz
    rcases hz with hz|hz
    · left
      exact hz.trans (Nat.mod_eq_of_lt (by have := Nat.mod_lt z hi; omega : z % 2^i < 2^i * 2)).symm
    · right
      exact hz.trans (Nat.mod_eq_of_lt (by have := Nat.mod_lt z hi; omega :
        z % 2^i + 2^i < 2^i * 2)).symm
  have ha := q a
  rw [show a % 2^i = b % 2^i from h] at ha
  rcases ha with ha | ha <;> rcases q b with hb | hb
  · exact .inl (ha.trans hb.symm)
  · exact .inr ((ha.add_right _).trans hb.symm)
  · right
    apply (ha.add_right _).trans
    rw [add_assoc, ← mul_two]
    exact (show b % 2^i + 2^i * 2 ≡ b % 2^i [MOD 2^i * 2] from Nat.add_mod_right _ _).trans hb.symm
  · exact .inl (ha.trans hb.symm)

lemma Moves.residues {T : Finset ℕ} {k : ℕ} (h : Moves T (range k)) (b : ℕ) :
    ∃ a ∈ T, a ≡ b [MOD 2^k] := by
  induction k with
  | zero =>
    obtain ⟨a,ha⟩ := h.1
    exact ⟨a,ha,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨a,ha,e⟩ := ih ⟨h.1,fun x hx i hi ↦ h.2 x hx i (range_mono (by omega) hi)⟩
    rcases residue_flip e with e|e
    · exact ⟨a,ha,e⟩
    obtain ⟨c,hc,f⟩ := h.2 a ha k (by simp)
    exact ⟨c,hc,f.trans e⟩

lemma lift_moves {D T I : Finset ℕ} {h : ℕ} (ht : Moves T I)
    (hi : I ⊆ range h) (hsub : ∀ x ∈ T, x < 2^h ∧ (x ∈ D ∨ x + 2^h ∈ D))
    (hb : ∀ a ∈ D, a < 2^h * 2) :
    Mask D I ∧ ((∀ x ∈ T, x ∈ D ∧ x + 2^h ∈ D) → Mask D (insert h I)) := by
  let U := D.filter fun a ↦ a % 2^h ∈ T
  have pre : ∀ x ∈ T, ∃ a ∈ U, a ≡ x [MOD 2^h] := by
    intro x hx
    obtain ⟨hl, hm⟩ := hsub x hx
    rcases hm with hm | hm
    · exact ⟨x, mem_filter.mpr ⟨hm,by rwa [Nat.mod_eq_of_lt hl]⟩,Nat.ModEq.refl _⟩
    · exact ⟨x + 2^h, mem_filter.mpr ⟨hm,by rwa [Nat.add_mod_right,Nat.mod_eq_of_lt hl]⟩,
        Nat.add_mod_right _ _⟩
  have hu : Moves U I := by
    constructor
    · obtain ⟨x,hx⟩ := ht.1
      obtain ⟨a,ha,-⟩ := pre x hx
      exact ⟨a,ha⟩
    intro a ha i ii
    obtain ⟨x,hx,hx'⟩ := ht.2 _ (mem_filter.mp ha).2 i ii
    obtain ⟨b,hb',he⟩ := pre x hx
    have dv : 2^(i+1) ∣ (2:ℕ)^h := pow_dvd_pow _ (mem_range.mp (hi ii))
    have ea : a % 2^h ≡ a [MOD 2^h] := Nat.mod_mod _ _
    exact ⟨b,hb',(he.of_dvd dv).trans (hx'.trans ((ea.of_dvd dv).add_right _))⟩
  have sub : U ⊆ D := filter_subset _ _
  refine ⟨⟨U,sub,hu⟩,fun H ↦ ⟨U,sub,hu.1,?_⟩⟩
  intro a ha i hi'
  rcases mem_insert.mp hi' with rfl|hi'
  · have hx := (mem_filter.mp ha).2
    have hlt := (hsub _ hx).1
    have c := H _ hx
    rw [pow_succ]
    rcases mod_split (hb a (sub ha)) with ha'|ha'
    · refine ⟨a % 2^i + 2^i,mem_filter.mpr ⟨c.2,?_⟩,?_⟩
      · rwa [Nat.add_mod_right,Nat.mod_eq_of_lt hlt]
      · exact congrArg (fun x ↦ (x + 2^i) % (2^i * 2)) ha'.symm
    · refine ⟨a % 2^i,mem_filter.mpr ⟨c.1,by rwa [Nat.mod_eq_of_lt hlt]⟩,?_⟩
      have he : a + 2^i = (a % 2^i) + 2^i * 2 := by omega
      rw [he]
      exact (show (a % 2^i) + 2^i * 2 ≡ a % 2^i [MOD 2^i * 2] from Nat.add_mod_right _ _).symm
  · exact hu.2 _ ha i hi'


/-- At least as many achievable switch sets as admissible digits. The top
bit creates a union (no switch needed) and an intersection (both choices). -/
lemma many_masks (h : ℕ) (D : Finset ℕ) (hd : ∀ a ∈ D, a < 2^h) :
    ∃ F : Finset (Finset ℕ), D.card ≤ F.card ∧ ∀ I ∈ F, I ⊆ range h ∧ Mask D I := by
  induction h generalizing D with
  | zero =>
    rcases eq_empty_or_nonempty D with rfl|h
    · exact ⟨∅,by simp⟩
    have h1 : D ⊆ range 1 := fun i hi ↦ mem_range.mpr (by simpa using hd i hi)
    refine ⟨{∅},by simpa using card_le_card h1,?_⟩
    intro I hI
    obtain rfl := mem_singleton.mp hI
    exact ⟨empty_subset _, D, Subset.rfl, h, by simp⟩
  | succ h ih =>
    simp only [pow_succ] at hd
    let A := (range (2^h)).filter (· ∈ D)
    let B := (range (2^h)).filter (fun a ↦ a + 2^h ∈ D)
    have hle : D.card ≤ A.card + B.card := by
      have e : D ⊆ A ∪ B.image (· + 2^h) := by
        intro a ha
        have q := hd _ ha
        by_cases hh : a < 2^h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hh,ha⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨a - 2^h,
            mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [Nat.sub_add_cancel (le_of_not_gt hh)]⟩,
            by omega⟩)
      exact (card_le_card e).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    have u : ∀ x ∈ A ∪ B, x < 2^h ∧ (x ∈ D ∨ x + 2^h ∈ D) := by
      simp only [A,B,mem_union,mem_filter,mem_range]
      tauto
    have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
    obtain ⟨F,hF,sF⟩ := ih (A ∪ B) (fun x hx ↦ (u x hx).1)
    obtain ⟨G,hG,sG⟩ := ih (A ∩ B) (fun x hx ↦ (u x (sub hx)).1)
    have ng : ∀ I ∈ G, h ∉ I := fun I hi hh ↦ lt_irrefl h (mem_range.mp ((sG _ hi).1 hh))
    have inj : Set.InjOn (insert h) (G : Set (Finset ℕ)) := by
      intro I hi J hj he
      have q := congrArg (fun s : Finset ℕ ↦ s.erase h) he
      simpa only [erase_insert (ng I hi),erase_insert (ng J hj)] using q
    have dis : Disjoint F (G.image (insert h)) := by
      apply disjoint_left.mpr
      intro I hf hg
      obtain ⟨J,hj,rfl⟩ := mem_image.mp hg
      exact lt_irrefl h (mem_range.mp ((sF _ hf).1 (mem_insert_self _ _)))
    refine ⟨F ∪ G.image (insert h),?_,?_⟩
    · rw [card_union_of_disjoint dis,card_image_iff.mpr inj]
      rw [← card_union_add_card_inter] at hle
      exact hle.trans (Nat.add_le_add hF hG)
    intro I hi
    rcases mem_union.mp hi with hf|hg
    · obtain ⟨hs,T,ht,ht'⟩ := sF I hf
      exact ⟨hs.trans (range_mono (by omega)),(lift_moves ht' hs (fun x hx ↦ u _ (ht hx)) hd).1⟩
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hg
    obtain ⟨hs,T,ht,ht'⟩ := sG J hj
    refine ⟨insert_subset (by simp) (hs.trans (range_mono (by omega))),
      (lift_moves ht' hs (fun x hx ↦ u _ (sub (ht hx))) hd).2 ?_⟩
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp (ht hx)
    exact ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩


lemma family_card {F : Finset (Finset ℕ)} {L s : ℕ}
    (hf : ∀ I ∈ F, I ⊆ range L ∧ I.card ≤ s) :
    F.card ≤ (L+1)^s := by
  classical
  let funs := (univ : Finset (Fin s → Fin (L+1)))
  let dec (f : Fin s → Fin (L+1)) := ((univ : Finset (Fin s)).image (fun j ↦ (f j).val)).erase L
  suffices h : F ⊆ funs.image dec by
    refine (card_le_card h).trans (card_image_le.trans ?_)
    simp [funs]
  intro I hI
  obtain ⟨hs,hc⟩ := hf I hI
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥I) (β := Fin s) (by simpa)
  let g : ↥I → Fin (L+1) := fun i ↦ ⟨i.val,Nat.lt_succ_of_lt (mem_range.mp (hs i.property))⟩
  let f : Fin s → Fin (L+1) := Function.extend e g (fun _ ↦ ⟨L,by omega⟩)
  refine mem_image.mpr ⟨f,mem_univ f,?_⟩
  ext i
  simp only [dec, mem_erase,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hi,j,rfl⟩
    by_cases he : ∃ a, e a = j
    · obtain ⟨a,rfl⟩ := he
      simpa only [f,e.injective.extend_apply,g] using a.property
    · simp [f, he] at hi
  · intro hi
    refine ⟨(mem_range.mp (hs hi)).ne, e ⟨i,hi⟩,?_⟩
    simp only [f,e.injective.extend_apply,g]

lemma prime_count {x r : ℕ} (h : x < 2^r) : x ≤ r + r * x.primeCounting := by
  have hpow : Nat.lcmUpto x ≤ (2^r)^x.primeCounting := by
    rw [Nat.lcmUpto_eq_prod_pow_log,← Nat.primesLE_card_eq_primeCounting,← prod_const]
    apply prod_le_prod (fun _ _ ↦ Nat.zero_le _)
    intro p hp
    have hp' := (Nat.prime_of_mem_primesLE hp).pos.trans_le (Nat.le_of_mem_primesLE hp)
    exact (Nat.pow_log_le_self p hp'.ne').trans h.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,pow_mul]
  exact (Chebyshev.two_pow_le_mul_lcmUpto x).trans (Nat.mul_le_mul h hpow)

def digits (L : ℕ) := insert 0 (primorial (L/2)).divisors

lemma digits_card (L : ℕ) : 2^(L/2).primeCounting < (digits L).card := by
  let x := L / 2
  let S := x.primesLE.powerset
  let p (A : Finset ℕ) := ∏ i ∈ A, i
  have sub : S.image p ⊆ (primorial x).divisors := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    apply Nat.mem_divisors.mpr
    refine ⟨?_,(primorial_pos _).ne'⟩
    rw [primorial_eq_prod_primesLE]
    exact prod_dvd_prod_of_subset A _ id (mem_powerset.mp hA)
  have fac : ∀ A ∈ S, (p A).primeFactors = A :=
    fun A ha ↦ Nat.primeFactors_prod (fun i hi ↦ Nat.prime_of_mem_primesLE (mem_powerset.mp ha hi))
  have inj : Set.InjOn p (↑S) := by
    intro A ha B hb e
    rw [← fac A ha,← fac B hb,e]
  have h := card_le_card sub
  rw [card_image_iff.mpr inj] at h
  simp only [S,card_powerset,Nat.primesLE_card_eq_primeCounting] at h
  rw [digits,card_insert_of_notMem (by simp)]
  exact Nat.lt_succ_of_le h

lemma digits_lt {L : ℕ} (hl : 0 < L) : ∀ a ∈ digits L, a < 2^L := by
  intro a ha
  rcases mem_insert.mp ha with rfl|hd
  · exact pow_pos (by decide) _
  apply lt_of_le_of_lt (Nat.le_of_dvd (primorial_pos _) (Nat.mem_divisors.mp hd).1)
  by_cases hx : L/2 = 0
  · rw [hx,primorial_zero]
    exact one_lt_pow₀ (by decide) hl.ne'
  apply (primorial_lt_four_pow _ hx).trans_le
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)


/-- The attainable switches occupy at least a reciprocal quadratic
fraction in the number of bits needed to specify the length. -/
lemma mask_exists {L r : ℕ} (hl : 0 < L) (hb : L < 2^r) :
    ∃ I ⊆ range L, L ≤ 3 * r^2 * I.card ∧ Mask (digits L) I := by
  obtain ⟨F,hF,hf⟩ := many_masks L (digits L) (digits_lt hl)
  have h₀ := (digits_card L).trans_le hF
  obtain ⟨I,hi,hmax⟩ := exists_max_image F card (card_pos.mp ((Nat.zero_le _).trans_lt h₀))
  refine ⟨I,(hf _ hi).1,?_,(hf _ hi).2⟩
  have h₁ := family_card (F:=F) (L:=L) (s:=I.card)
    (fun J hj ↦ ⟨(hf _ hj).1,hmax _ hj⟩)
  have h₂ : (L/2).primeCounting < r * I.card := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact h₀.trans_le (h₁.trans (Nat.pow_le_pow_left hb _))
  have hx := prime_count (x:=L/2) (r:=r) (by omega)
  have h₃ : L / 2 ≤ r^2 * I.card := by
    calc
      _ ≤ r * ((L/2).primeCounting + 1) := by rw [mul_add,mul_one,add_comm]; exact hx
      _ ≤ r * (r * I.card) := Nat.mul_le_mul_left r h₂
      _ = _ := by ring
  have hp : 0 < r * I.card := by omega
  have hp' : 0 < r^2 * I.card := by
    rw [sq, mul_assoc]
    exact Nat.mul_pos (Nat.pos_of_mul_pos_right hp) hp
  rw [mul_assoc]
  omega


/-- A possible summand, before the total sum restricts the power of two. -/
def Atom (u a : ℕ) : Prop := ∃ i d : ℕ, d ∣ primorial u ∧ a = 2^i * d

def Rep (u c x : ℕ) : Prop :=
  ∃ S : Multiset ℕ, S.sum = x ∧ S.card ≤ c ∧ ∀ a ∈ S, Atom u a

lemma Rep.zero (u c : ℕ) : Rep u c 0 := ⟨0,by simp⟩

lemma Atom.single {u x : ℕ} (h : Atom u x) : Rep u 1 x := by
  exact ⟨{x},by simpa⟩

lemma Rep.add {u c b x y : ℕ} (h : Rep u c x) (g : Rep u b y) :
    Rep u (c+b) (x+y) := by
  obtain ⟨S,rfl,hs,hs'⟩ := h
  obtain ⟨T,rfl,ht,ht'⟩ := g
  refine ⟨S+T,Multiset.sum_add _ _,?_,fun a ha ↦ ?_⟩
  · rw [Multiset.card_add]; exact Nat.add_le_add hs ht
  exact (Multiset.mem_add.mp ha).elim (hs' a) (ht' a)

lemma Rep.mono {u c b x : ℕ} (h : Rep u c x) (le : c ≤ b) : Rep u b x := by
  obtain ⟨S,rfl,hs,hs'⟩ := h
  exact ⟨S,rfl,hs.trans le,hs'⟩

def Can (u k c : ℕ) (I : Finset ℕ) : Prop :=
  ∃ T, Moves T I ∧ ∀ x ∈ T, x ≤ c*2^k ∧ Rep u c x

lemma Can.empty (u k c : ℕ) : Can u k c ∅ := by
  refine ⟨{0},⟨by simp, by simp⟩,fun x hx ↦ ?_⟩
  obtain rfl := mem_singleton.mp hx
  exact ⟨Nat.zero_le _,Rep.zero _ _⟩

lemma Can.mono {u k c b : ℕ} {I J : Finset ℕ} (h : Can u k c I) (le : c ≤ b)
    (sub : J ⊆ I) : Can u k b J := by
  obtain ⟨T,ht,f⟩ := h
  refine ⟨T,⟨ht.1,fun a ha i hi ↦ ht.2 _ ha _ (sub hi)⟩,fun x hx ↦ ?_⟩
  exact ⟨(f x hx).1.trans (Nat.mul_le_mul_right _ le),(f x hx).2.mono le⟩

lemma Can.union {u k c b : ℕ} {I J : Finset ℕ} (h : Can u k c I) (g : Can u k b J) :
    Can u k (c+b) (I ∪ J) := by
  obtain ⟨S,hs,f⟩ := h
  obtain ⟨T,ht,g⟩ := g
  let U := (S ×ˢ T).image (fun p ↦ p.1 + p.2)
  have add : ∀ x ∈ S, ∀ y ∈ T, x+y ∈ U := by
    intro x hx y hy
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have dec : ∀ a ∈ U, ∃ x ∈ S, ∃ y ∈ T, a = x+y := by
    intro a ha
    obtain ⟨⟨x,y⟩, hp,rfl⟩ := mem_image.mp ha
    exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,rfl⟩
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · obtain ⟨x,hx⟩ := hs.1
    obtain ⟨y,hy⟩ := ht.1
    exact ⟨_,add x hx y hy⟩
  · intro a ha i hi
    obtain ⟨x,hx,y,hy,rfl⟩ := dec _ ha
    rcases mem_union.mp hi with ii|ii
    · obtain ⟨z,hz,he⟩ := hs.2 _ hx i ii
      exact ⟨_,add z hz y hy,by simpa only [add_right_comm x _ y] using he.add_right y⟩
    · obtain ⟨z,hz,he⟩ := ht.2 _ hy i ii
      exact ⟨_,add x hx z hz,by simpa only [add_assoc] using he.add_left x⟩
  intro a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := dec _ ha
  rw [add_mul]
  exact ⟨Nat.add_le_add (f _ hx).1 (g _ hy).1,(f _ hx).2.add (g _ hy).2⟩

lemma shifted_digit {L k u : ℕ} {I : Finset ℕ} (hl : 0 < L) (hu : L ≤ u)
    (hm : Mask (digits L) I) {v : ℕ} (hv : v + L ≤ k) :
    Can u k 1 (I.image (v + ·)) := by
  obtain ⟨T,hs,ht⟩ := hm
  let U := T.image (2^v * ·)
  refine ⟨U,⟨ht.1.image _,?_⟩,?_⟩
  · intro a ha i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,he⟩ := ht.2 _ hx j hj
    refine ⟨_,mem_image_of_mem _ hz,?_⟩
    rw [add_assoc v j 1,pow_add 2 v (j+1),pow_add 2 v j,← mul_add]
    exact he.mul_left' _
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  constructor
  · rw [one_mul]
    apply (Nat.mul_le_mul_left (2^v) (digits_lt hl _ (hs hx)).le).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hv
  rcases mem_insert.mp (hs hx) with rfl|hd
  · rw [mul_zero]; exact Rep.zero _ _
  exact Atom.single ⟨v,x,(Nat.mem_divisors.mp hd).1.trans
    (primorial_dvd_primorial (by omega)),rfl⟩


/-- Double count the pairs (target digit, available switch) for a band.
The shift is their difference and there are at most 2L possible shifts. -/
lemma good_shift {L D b k : ℕ} {I S : Finset ℕ}
    (hl : 0 < L) (hi : I ⊆ range L) (hd : L ≤ D*I.card)
    (hleft : L ≤ b+1) (hright : b+2*L ≤ k+1) (hs : S ⊆ Ico b (b+L)) :
    ∃ v, v + L ≤ k ∧ S.card ≤ 2 * D * (S ∩ I.image (v + ·)).card := by
  let A := Ico (b+1-L) (b+L)
  let cnt (x v : ℕ) := if x ∈ I.image (v + ·) then (1:ℕ) else 0
  have ca : A.card ≤ 2*L := by unfold A; rw [Nat.card_Ico]; omega
  have count : ∀ x ∈ S, I.card ≤ ∑ v ∈ A, cnt x v := by
    intro x hx
    obtain ⟨lo,up⟩ := mem_Ico.mp (hs hx)
    have hdiff : Set.InjOn (x - ·) (I : Set ℕ) := by
      intro i ii j ij he
      have li := mem_range.mp (hi ii)
      have lj := mem_range.mp (hi ij)
      change x - i = x - j at he
      omega
    simp only [cnt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [← card_image_iff.mpr hdiff]
    apply card_le_card
    intro v hv
    obtain ⟨i,ii,rfl⟩ := mem_image.mp hv
    have li := mem_range.mp (hi ii)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,mem_image.mpr ⟨i,ii,by omega⟩⟩
  have hA : A.Nonempty := ⟨b,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image A (fun a ↦ ∑ x ∈ S, cnt x a) hA
  have hvc := mem_Ico.mp hv
  refine ⟨v,by omega,?_⟩
  have ci : 0 < I.card := Nat.pos_of_mul_pos_left (hl.trans_le hd)
  apply le_of_mul_le_mul_right _ ci
  calc
    _ = ∑ _ ∈ S, I.card := by simp
    _ ≤ ∑ x ∈ S, ∑ a ∈ A, cnt x a := sum_le_sum count
    _ = ∑ a ∈ A, ∑ x ∈ S, cnt x a := sum_comm
    _ ≤ ∑ _ ∈ A, ∑ x ∈ S, cnt x v := sum_le_sum hmax
    _ = A.card * (S ∩ I.image (v + ·)).card := by
      simp only [cnt,← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,Nat.cast_id]
    _ ≤ 2 * (D * I.card) * (S ∩ I.image (v + ·)).card :=
      Nat.mul_le_mul_right _ (ca.trans (Nat.mul_le_mul_left _ hd))
    _ = _ := by ring


/-- A generic greedy lemma. If one unit of cost covers a fraction 1/B
of every remaining set, then 2B units can at least halve the set. -/
lemma half_cover {Ω : Finset ℕ} {u k B : ℕ}
    (greedy : ∀ S ⊆ Ω, ∃ T ⊆ S, S.card ≤ B*T.card ∧ Can u k 1 T)
    (hp : 0 < B) (n t : ℕ) (S : Finset ℕ) (hs : S ⊆ Ω) (h : 2*B*S.card ≤ n*t) :
    ∃ R ⊆ S, 2*R.card ≤ n ∧ Can u k t (S \ R) := by
  induction t generalizing S with
  | zero =>
    have ee : S = ∅ := by
      rw [← card_eq_zero]
      by_contra! hc
      have := Nat.mul_pos (by positivity : 0 < 2*B) (Nat.pos_of_ne_zero hc)
      omega
    subst S
    exact ⟨∅,Subset.rfl,by simp,by simpa using Can.empty u k 0⟩
  | succ t ih =>
    by_cases he : 2*S.card ≤ n
    · exact ⟨S,Subset.rfl,he,by simpa using Can.empty u k (t+1)⟩
    obtain ⟨T,ht,hh,g⟩ := greedy S hs
    have hstep : 2*B*(S \ T).card ≤ n*t := by
      have hlen := card_sdiff_add_card_eq_card ht
      rw [← hlen, mul_add, Nat.mul_succ] at h
      rw [mul_assoc 2 B T.card] at h
      omega
    obtain ⟨R,hr,hc,gg⟩ := ih _ (sdiff_subset.trans hs) hstep
    refine ⟨R,hr.trans sdiff_subset,hc,(gg.union g).mono le_rfl ?_⟩
    intro x hx
    simp only [Finset.mem_sdiff,mem_union] at hx ⊢
    tauto

lemma log_cover {Ω : Finset ℕ} {u k B : ℕ}
    (greedy : ∀ S ⊆ Ω, ∃ T ⊆ S, S.card ≤ B*T.card ∧ Can u k 1 T)
    (hp : 0 < B) (r : ℕ) {S : Finset ℕ} (hs : S ⊆ Ω) (h : S.card < 2^r) :
    Can u k (r * (2*B)) S := by
  induction r generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by simpa using h)
    subst S
    exact Can.empty _ _ _
  | succ r ih =>
    obtain ⟨R,hr,hc,g⟩ := half_cover greedy hp S.card (2*B) S hs (le_of_eq (mul_comm _ _))
    rw [pow_succ] at h
    rw [Nat.succ_mul]
    exact ((ih (hr.trans hs) (by omega)).union g).mono le_rfl (by
      intro i hi
      simp only [mem_union,Finset.mem_sdiff]; tauto)


lemma can_band {u k r : ℕ} (hku : k ≤ u) (hu : u < 2^r) (hr : 0 < r)
    {L b : ℕ} (hl : 0 < L) (hleft : L ≤ b+1) (hright : b+2*L ≤ k+1) :
    Can u k (12*r^3) (Ico b (b+L)) := by
  have hl' : L < 2^r := by omega
  obtain ⟨I,hi,hd,hm⟩ := mask_exists hl hl'
  let B := 2 * (3*r^2)
  have step : ∀ S ⊆ Ico b (b+L), ∃ T ⊆ S, S.card ≤ B * T.card ∧ Can u k 1 T := by
    intro S hs
    obtain ⟨v,hv,hc⟩ := good_shift hl hi hd hleft hright hs
    exact ⟨_,inter_subset_left,hc,(shifted_digit hl (by omega : L ≤ u) hm hv).mono
      le_rfl inter_subset_right⟩
  have c : (Ico b (b+L)).card < 2^r := by simpa
  rw [show 12*r^3 = r * (2*B) by unfold B; ring]
  exact log_cover step (by unfold B; positivity) r Subset.rfl c


/-- Intervals that have room for shifts on at least one side are split
into a central band and a shorter interval with a similar margin. -/
lemma can_margin {u k r : ℕ} (hku : k ≤ u) (hu : u < 2^r) (hr : 0 < r)
    {t L b : ℕ} (ht : L < 2^t) (hb : b+L ≤ k)
    (slack : L ≤ b+1 ∨ b+2*L ≤ k+1) :
    Can u k (t*(12*r^3)) (Ico b (b+L)) := by
  induction t generalizing b L with
  | zero =>
    have : L = 0 := by simpa using ht
    simpa [this] using (Can.empty u k 0)
  | succ t ih =>
    by_cases hz : L = 0
    · simpa [hz] using (Can.empty u k ((t+1)*(12*r^3)))
    rw [pow_succ] at ht
    let a := L / 2
    have hh : a < 2^t := by unfold a; omega
    have eq : L = 2*a ∨ L = 2*a + 1 := by unfold a; omega
    have pos : 0 < L - a := by omega
    rw [Nat.succ_mul]
    rcases slack with sl|sl
    · have left := can_band hku hu hr (b:=b) pos (by omega) (by omega)
      have right := ih (b:=b+(L-a)) hh (by omega) (.inl (by omega))
      refine (right.union left).mono le_rfl ?_
      intro x
      simp only [mem_Ico,mem_union]
      omega
    · have left := ih (b:=b) hh (by omega) (.inr (by omega))
      have right := can_band hku hu hr (b:=b+a) pos (by omega) (by omega)
      refine (left.union right).mono le_rfl ?_
      intro x
      simp only [mem_Ico,mem_union]
      omega

lemma can_all {u k r : ℕ} (hku : k ≤ u) (hu : u < 2^r) (hr : 0 < r) :
    Can u k (24*r^4) (range k) := by
  have left := can_margin hku hu hr (b:=0) (L:=k/2) (t:=r) (by omega) (by omega)
    (.inr (by omega))
  have right := can_margin hku hu hr (b:=k/2) (L:=k-k/2) (t:=r) (by omega) (by omega)
    (.inl (by omega))
  refine (left.union right).mono (le_of_eq (by ring)) ?_
  intro x
  simp only [mem_Ico,mem_union,mem_range]
  omega


/-- Reserve a few high places and add their binary expansion at the end. -/
lemma binary_aux (u q k x : ℕ) (h : x < 2^q) : Rep u q (2^k * x) := by
  induction q generalizing k x with
  | zero =>
    have : x = 0 := by simpa using h
    rw [this,mul_zero]
    exact Rep.zero _ _
  | succ q ih =>
    rw [pow_succ] at h
    have r := ih (k+1) (x/2) (by omega)
    have e : Rep u 1 (2^k * (x%2)) := by
      rcases Nat.mod_two_eq_zero_or_one x with he|he
      · rw [he,mul_zero]; exact Rep.zero _ _
      · rw [he]; exact Atom.single ⟨k,1,one_dvd _,rfl⟩
    have eq : 2^k * x = 2^(k+1) * (x/2) + 2^k * (x%2) := by
      rw [pow_succ,mul_assoc,← mul_add]
      congr 1
      omega
    rw [eq]
    exact r.add e

lemma budget {r : ℕ} (hr : 0 < r) : 24*r^4 ≤ 2^(9*r) := by
  have hv : 24 ≤ (2:ℕ)^(5*r) := by
    apply le_trans (b:=(2:ℕ)^5) (by decide)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^(5*r) * ((2^r)^4) := Nat.mul_le_mul hv (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

lemma rep_all {u r m : ℕ} (hu : u < 2^r) (hr : 0 < r) (hm : m < 2^u) :
    Rep u (24*r^4 + (9*r+1)) m := by
  by_cases hz : m = 0
  · rw [hz]; exact Rep.zero _ _
  let h := m.log2
  let q := 9*r
  have lo : 2^h ≤ m := Nat.log2_self_le hz
  have up : m < 2^(h+1) := Nat.lt_log2_self
  by_cases hq : h ≤ q
  · have hl : m < 2^(q+1) := up.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hrep := binary_aux u (q+1) 0 m hl
    simp only [pow_zero,one_mul] at hrep
    exact hrep.mono (Nat.le_add_left _ _)
  let k := h - q
  have hk : k ≤ u := by
    have : h < u := (Nat.log2_lt hz).mpr hm
    omega
  obtain ⟨T,ht,f⟩ := can_all hk hu hr
  obtain ⟨a,ha,he⟩ := ht.residues m
  obtain ⟨hla,hra⟩ := f _ ha
  have la : a ≤ m := by
    apply hla.trans
    apply (Nat.mul_le_mul_right _ (budget hr)).trans
    rw [← pow_add,show 9*r+k=h by unfold k q; omega]
    exact lo
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' la).mp he
  have hx' : x < 2^(q+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k))
    rw [← hx,← pow_add,show k + (q+1) = h+1 by omega]
    omega
  have add := hra.add (binary_aux u _ k _ hx')
  rw [← hx, Nat.add_sub_of_le la] at add
  exact add

def Short (P w m : ℕ) : Prop := ∃ S : Finset ℕ,
    (∑ a ∈ S, a) = m ∧ S.card ≤ w ∧ ∀ a ∈ S, a ∣ P

def Host (u : ℕ) := 2^u * primorial u

lemma Atom.twice {u a : ℕ} (h : Atom u a) : Atom u (a + a) := by
  obtain ⟨i,d,hd,rfl⟩ := h
  exact ⟨i+1,d,hd,by rw [pow_succ]; ring⟩

lemma Atom.dvd_host {u a : ℕ} (h : Atom u a) (ha : a ≤ 2^u) : a ∣ Host u := by
  obtain ⟨i,d,hd,rfl⟩ := h
  have hp := Nat.pos_of_dvd_of_pos hd (primorial_pos _)
  have hi : i ≤ u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_right _ hp).trans ha
  exact Nat.mul_dvd_mul (pow_dvd_pow _ hi) hd

lemma Rep.short {u w m : ℕ} (h : Rep u w m) (hm : m ≤ 2^u) : Short (Host u) w m := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    obtain ⟨S,rfl,hw,hs⟩ := h
    by_cases hh : S.Nodup
    · let D : Finset ℕ := ⟨S,hh⟩
      have e : (∑ x ∈ D, x) = S.sum := by simp [Finset.sum,D]
      refine ⟨D,e,hw,fun a ha ↦ (hs a ha).dvd_host ?_⟩
      rw [← e] at hm
      exact (single_le_sum (f:=fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) ha).trans hm
    rw [Multiset.nodup_iff_ne_cons_cons] at hh
    push Not at hh
    obtain ⟨a,T,rfl⟩ := hh
    simp only [Multiset.card_cons] at hw
    have ha := hs a (by simp)
    have rep : Rep u (T.card + 1) (a ::ₘ a ::ₘ T).sum := by
      refine ⟨(a+a) ::ₘ T,by simp [add_assoc],by simp,?_⟩
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | ht
      · exact ha.twice
      exact hs x (by simp [ht])
    obtain ⟨D,hD,cD,dD⟩ := ih _ (show T.card + 1 < w by omega) rep
    exact ⟨D,hD,by omega,dD⟩

def AllShort (P c : ℕ) : Prop := ∀ m ≤ P, Short P c m

lemma AllShort.mono {P c d : ℕ} (h : AllShort P c) (hc : c ≤ d) : AllShort P d := by
  intro m hm
  obtain ⟨S,he,hc',hs⟩ := h m hm
  exact ⟨S,he,hc'.trans hc,hs⟩

lemma AllShort.le {P c : ℕ} (h : AllShort P c) (hp : 0 < P) : practicalH P ≤ c := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨S,he,hc,hs⟩ := h m (mem_Icc.mp hm).2
  refine le_trans (Nat.sInf_le ?_) hc
  exact ⟨S,fun a ha ↦ Nat.mem_divisors.mpr ⟨hs a ha,hp.ne'⟩,rfl,S,Subset.rfl,he.symm⟩

lemma Short.join {P B c d m : ℕ} (hb : 0 < B)
    (h : Short P c m) (hm : m < B) {M t : ℕ} (hd : P ∣ M) (ht : Short M d t)
    (hM : 0 < M) : Short (B*M) (c+d) (m+B*t) := by
  obtain ⟨S,rfl,hc,hs⟩ := h
  obtain ⟨T,rfl,hc',hs'⟩ := ht
  have hinj : Set.InjOn (B * ·) (T:Set ℕ) := by
    intro a ha b hb' he
    exact Nat.eq_of_mul_eq_mul_left hb he
  have hdis : Disjoint S (T.image (B * ·)) := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
    have hp' := Nat.pos_of_dvd_of_pos (hs' _ hx) hM
    have lt : B*x < B :=
      (single_le_sum (f:=fun z : ℕ ↦ z) (fun _ _ ↦ Nat.zero_le _) ha).trans_lt hm
    exact lt.not_ge (Nat.le_mul_of_pos_right _ hp')
  refine ⟨S ∪ T.image (B * ·),?_,?_,?_⟩
  · rw [sum_union hdis,sum_image hinj,mul_sum]
  · rw [card_union_of_disjoint hdis,card_image_iff.mpr hinj]
    exact Nat.add_le_add hc hc'
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact (hs a ha).trans (hd.trans (dvd_mul_left _ _))
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact Nat.mul_dvd_mul_left _ (hs' _ hx)

def Smooth (A B : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ B → p ≤ A

lemma peel {A B t : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hle : B ≤ A^(t+1)) (hs : Smooth A B) :
    ∃ b d : ℕ, B = b*d ∧ 0 < b ∧ 0 < d ∧ b ≤ A*A ∧ d ≤ A^t := by
  classical
  by_cases he : B ≤ A
  · exact ⟨B,1,by simp,hb,by decide,he.trans (Nat.le_mul_of_pos_right _ ha),
      Nat.one_le_pow _ _ ha⟩
  have big : ∃ b : ℕ, b ∣ B ∧ A < b := ⟨B,dvd_refl _,by omega⟩
  let b := Nat.find big
  obtain ⟨db,gb⟩ := Nat.find_spec big
  change b ∣ B at db
  change A < b at gb
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hpa := hs _ hp (hpb.trans db)
  have bsmall : b ≤ A*A := by
    obtain ⟨x,hx⟩ := hpb
    have xlt : x < b := by
      have hxp : 0 < x := by
        by_contra! hl
        have he : x = 0 := by omega
        rw [he,mul_zero] at hx
        omega
      rw [hx]
      exact lt_mul_of_one_lt_left hxp hp.one_lt
    have xsmall : x ≤ A := by
      by_contra! l
      apply xlt.not_ge
      exact Nat.find_min' big ⟨(show x ∣ b from ⟨p,by rw [hx,mul_comm]⟩).trans db,l⟩
    rw [hx]
    exact Nat.mul_le_mul hpa xsmall
  obtain ⟨d,hd⟩ := db
  rw [hd] at hb
  have dp := Nat.pos_of_mul_pos_left hb
  refine ⟨b,d,hd,by omega,dp,bsmall,?_⟩
  rw [hd,pow_succ'] at hle
  exact le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ gb.le).trans hle) ha

/-- Lift a digit representation through a product of small-prime radices.
Every summand in the remainder is smaller than the next radix. -/
lemma expand {P A w c : ℕ} (hp : 0 < P) (ha : 0 < A) (h : AllShort P c)
    (hsmall : ∀ x < A*A, Short P w x)
    {B t : ℕ} (hb : 0 < B) (hle : B ≤ A^t) (hs : Smooth A B) :
    AllShort (P*B) (c+t*w) := by
  induction t generalizing B with
  | zero =>
    rw [pow_zero] at hle
    have he : B = 1 := by omega
    simpa [he]
  | succ t ih =>
    obtain ⟨b,d,rfl,bs,ds,ble,dle⟩ := peel ha hb hle hs
    have prev := ih ds dle (fun p hg hd ↦ hs p hg (hd.trans (dvd_mul_left _ _)))
    rw [show P*(b*d) = b*(P*d) by ring, Nat.succ_mul, ← add_assoc, add_comm _ w]
    intro m hm
    have hq : m/b ≤ P*d := Nat.div_le_of_le_mul hm
    have rem := Nat.mod_lt m bs
    have step := Short.join bs (hsmall _ (rem.trans_le ble)) rem
      (dvd_mul_right _ _) (prev _ hq) (Nat.mul_pos hp ds)
    rwa [Nat.mod_add_div] at step

lemma bit_base {P m : ℕ} (hm : m ≤ 1) : Short P 1 m := by
  interval_cases m
  · exact ⟨∅,by simp⟩
  · exact ⟨{1},by simp⟩

lemma powers_short (u : ℕ) : AllShort (2^u) (u+1) := by
  induction u with
  | zero =>
    rw [pow_zero]
    exact fun _ hm ↦ bit_base hm
  | succ u ih =>
    intro m hm
    rw [pow_succ'] at hm ⊢
    have hq : m/2 ≤ 2^u := Nat.div_le_of_le_mul hm
    have hr := Nat.mod_lt m (by decide : 0 < 2)
    have step := Short.join (by decide : 0 < 2) (bit_base (P:=2^u) (m:=m%2) (by omega)) hr
      (dvd_refl _) (ih (m/2) hq) (by positivity)
    rwa [Nat.mod_add_div,add_comm 1] at step

lemma smooth_primorial {u A : ℕ} (hu : u ≤ A) : Smooth A (primorial u) := by
  intro p hp hd
  have hm := hp.mem_primeFactors hd (primorial_pos _).ne'
  rw [primeFactors_primorial] at hm
  exact (Nat.le_of_mem_primesLE hm).trans hu

lemma smooth_host {u A : ℕ} (hu : u ≤ A) (ha : 2 ≤ A) : Smooth A (Host u) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact (Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)).trans ha
  exact smooth_primorial hu p hp h

lemma host_pos (u : ℕ) : 0 < Host u := Nat.mul_pos (by positivity) (primorial_pos _)

lemma host_size (u : ℕ) : Host u ≤ 2^(3*u) := by
  unfold Host
  apply (Nat.mul_le_mul_left _ (primorial_le_four_pow u)).trans
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; omega)

lemma start : AllShort (Host 16) (17+4*17) := by
  refine expand (A:=2^8) (by positivity) (by decide) (powers_short 16) ?_
    (primorial_pos 16) ?_ (smooth_primorial (by decide))
  · exact fun x hx ↦ powers_short 16 x (le_of_lt hx)
  · exact (primorial_le_four_pow 16).trans (by decide)

def level (i : ℕ) := 8 * 2^i

lemma level_succ (i : ℕ) : level (i+1) = 2*level i := by
  unfold level
  rw [pow_succ]
  ring

lemma level_min (i : ℕ) : 8 ≤ level i := Nat.le_mul_of_pos_right 8 (pow_pos (by decide : (0:ℕ) < 2) i)

lemma capacity (i : ℕ) : 12*level i ≤ 2^(level i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [level_succ,two_mul,pow_add]
    have h := level_min i
    have he : 2 ≤ 2^(level i) := by omega
    apply le_trans _ (Nat.mul_le_mul he ih)
    omega

lemma host_dvd {u v : ℕ} (h : u ≤ v) : Host u ∣ Host v :=
  Nat.mul_dvd_mul (pow_dvd_pow _ h) (primorial_dvd_primorial h)

/-- The quotient of consecutive hosts consists of at most twelve
radices, each within the range of the small-sum construction. -/
lemma at_level {n w : ℕ} (hs : ∀ u ≤ n, ∀ m < 2^u, Short (Host u) w m)
    (i : ℕ) (hi : 2*level i ≤ n) :
    AllShort (Host (2*level i)) (85 + i*(12*w)) := by
  induction i with
  | zero =>
    simpa only [level,pow_zero,mul_one,zero_mul,add_zero] using start
  | succ i ih =>
    rw [level_succ] at hi ⊢
    let A := 2^(level i)
    have ha := capacity i
    have ha' := level_min i
    have ha₀ : 0 < A := by unfold A; positivity
    have prev := ih (by omega)
    obtain ⟨B,hB⟩ := host_dvd (u:=2*level i) (v:=2*(2*level i)) (by omega)
    have hpB : 0 < B := Nat.pos_of_dvd_of_pos (show B ∣ Host (2*(2*level i)) from
      by rw [hB]; exact dvd_mul_left _ _) (host_pos _)
    have smooth : Smooth A B := by
      intro p hp hd
      refine smooth_host (u:=2*(2*level i)) (by unfold A; omega) (by unfold A; omega) p hp ?_
      rw [hB]
      exact hd.trans (dvd_mul_left _ _)
    have size : B ≤ A^12 := by
      refine (Nat.le_mul_of_pos_left _ (host_pos (2*level i))).trans ?_
      rw [← hB]
      apply (host_size _).trans
      unfold A
      rw [← pow_mul]
      exact le_of_eq (by congr 1; omega)
    rw [hB,Nat.succ_mul i,← add_assoc]
    apply expand (host_pos _) ha₀ prev _ hpB size smooth
    intro x hx
    apply hs _ (by omega)
    rwa [two_mul,pow_add]

lemma two_factorial (u : ℕ) : 2^u ∣ (2*u).factorial := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ',Nat.mul_succ,Nat.factorial_succ]
    exact Nat.mul_dvd_mul (by omega) (ih.trans (Nat.factorial_dvd_factorial (by omega)))

lemma host_factorial {u n : ℕ} (h : 3*u ≤ n) : Host u ∣ n.factorial := by
  apply dvd_trans (Nat.mul_dvd_mul (two_factorial u)
    ((Nat.primorial_dvd_lcmUpto u).trans (Nat.lcmUpto_dvd_factorial u)))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
    (Nat.factorial_dvd_factorial (by omega))

/-- A dyadic choice of host just below n, followed by at most 12r
bounded radices, suffices for the entire factorial. -/
lemma transfer {n r w : ℕ} (hn : 48 ≤ n) (hr : n < 2^r)
    (hs : ∀ u ≤ n, ∀ m < 2^u, Short (Host u) w m) :
    practicalH n.factorial ≤ 85 + 24*r*w := by
  let i := (n/48).log2
  have low : 2^i ≤ n/48 := Nat.log2_self_le (by omega)
  have high : n/48 < 2^(i+1) := Nat.lt_log2_self
  have ir : i < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_le_of_lt (low.trans (Nat.div_le_self _ _)) hr)
  rw [pow_succ] at high
  have hlo : 6*level i ≤ n := by unfold level; omega
  have hhi : n < 12*level i := by unfold level; omega
  let A := 2^(level i)
  have ha : n < A := hhi.trans_le (capacity i)
  have ha₀ : 0 < A := by omega
  have hf := Nat.factorial_pos n
  obtain ⟨B,hB⟩ := host_factorial (u:=2*level i) (n:=n) (by omega)
  have hdB : B ∣ n.factorial := by rw [hB]; exact dvd_mul_left _ _
  have hbp := Nat.pos_of_dvd_of_pos hdB hf
  have hb : B ≤ A^(12*r) := by
    apply (Nat.le_of_dvd hf hdB).trans
    apply (Nat.factorial_le_pow n).trans
    apply (Nat.pow_le_pow_left hr.le n).trans
    unfold A
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left r hhi.le).trans (le_of_eq (by ring))
  have sm : Smooth A B := fun p hp hd ↦ (hp.dvd_factorial.mp (hd.trans hdB)).trans ha.le
  have lv := at_level hs i (by omega)
  have small : ∀ x < A*A, Short (Host (2*level i)) w x := by
    intro x hx
    apply hs _ (by omega)
    rwa [two_mul,pow_add]
  have fin := expand (host_pos _) ha₀ lv small hbp hb sm
  rw [← hB] at fin
  apply (fin.le hf).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ ir.le) _) _).trans
  exact le_of_eq (by ring)

lemma five {n : ℕ} (hn : 48 ≤ n) : practicalH n.factorial ≤ 901*(n.log2+1)^5 := by
  let r := n.log2+1
  have h : n < 2^r := Nat.lt_log2_self
  have hr : 0 < r := by unfold r; omega
  have hs : ∀ u ≤ n, ∀ m < 2^u, Short (Host u) (24*r^4 + (9*r+1)) m :=
    fun u hu m hm ↦ (rep_all (hu.trans_lt h) hr hm).short hm.le
  have e₁ : 1 ≤ r^5 := Nat.one_le_pow _ _ hr
  have e₂ : r ≤ r^5 := by simpa using Nat.pow_le_pow_right hr (by decide : 1 ≤ 5)
  have e₃ : r^2 ≤ r^5 := Nat.pow_le_pow_right hr (by decide)
  apply (transfer hn h hs).trans
  change _ ≤ 901*r^5
  linarith

open Real

def C : ℝ := 901 * (1 / log 2 + 1)^5

lemma eventual_five :
    ∀ᶠ n : ℕ in atTop, (practicalH n.factorial : ℝ) ≤ C * (log n)^5 := by
  filter_upwards [eventually_ge_atTop 48,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hlog
  change 1 ≤ log n at hlog
  have hx : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have lh := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at lh
  have hp : 0 < log 2 := log_pos (by norm_num)
  have le : (n.log2 : ℝ)+1 ≤ (1/log 2+1)*log n := by
    have lb : (n.log2 : ℝ) ≤ log n / log 2 := (le_div_iff₀ hp).mpr lh
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add lb hlog
  have bd : (practicalH n.factorial : ℝ) ≤ 901*((n.log2:ℝ)+1)^5 := by exact_mod_cast five hn
  rw [C,mul_assoc,← mul_pow]
  exact bd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le _) (by norm_num))

lemma sixth :
    ∀ᶠ n : ℕ in atTop, (practicalH n.factorial : ℝ) < (log n)^(6:ℝ) := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventual_five,t.eventually_gt_atTop C,t.eventually_gt_atTop 0] with n hn hC h₀
  change C < log n at hC
  change 0 < log n at h₀
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,rpow_natCast,pow_succ']
  exact hn.trans_lt (mul_lt_mul_of_pos_right hC (by positivity))

lemma lg_fact {n : ℕ} (hn : 14 ≤ n) : (n:ℝ) ≤ log (n.factorial : ℝ) := by
  have haz : 8^(n-7) ≤ n.factorial := by
    apply (Nat.le_mul_of_pos_left _ (Nat.factorial_pos 7)).trans
    simpa only [Nat.add_sub_of_le (show 7 ≤ n by omega)] using
      (Nat.factorial_mul_pow_le_factorial (m:=7) (n:=n-7))
  have hr : (8:ℝ)^(n-7) ≤ n.factorial := by exact_mod_cast haz
  have ll : (2:ℝ) ≤ log 8 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hlog
  apply le_trans _ hlog
  apply le_trans _ (mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg _))
  exact_mod_cast (show n ≤ (n-7)*2 by omega)

lemma infinitely_many :
    ∃ᶠ m : ℕ in atTop, Nat.IsPractical m ∧ (practicalH m : ℝ) < (log (log m))^(6:ℝ) := by
  rw [frequently_atTop]
  intro a
  obtain ⟨n,ha,hn,h⟩ := ((eventually_ge_atTop a).and
    ((eventually_ge_atTop 14).and sixth)).exists
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have le := Real.log_le_log (by linarith : (0:ℝ) < n) (lg_fact hn)
  exact ⟨n.factorial,ha.trans (Nat.self_le_factorial n),factorial_isPractical n,
    h.trans_le (Real.rpow_le_rpow (Real.log_nonneg hp) le (by norm_num))⟩

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, Nat.IsPractical m ∧
      (practicalH m : ℝ) < (log (log m)) ^ C :=
  ⟨6,by norm_num,infinitely_many⟩

end
end OpenProblemsAttempt
