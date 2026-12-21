import minor.ForkPrices

/-!
# A three-petal menu with two common points in two of the petals

The disjoint petal receives four tenths and both of the others receive
three tenths on every eligible input. Only eligible codes contribute.
-/

namespace FranklFour.High.Twin
open Finset Minor
open scoped Classical
noncomputable section

def lone : Cell := {2,3,4}
def left : Cell := {0,1,5}
def right : Cell := {0,1,6}
def star : Finset Cell := {lone,left,right}
def fee (e : Cell) : ℚ := if e = lone then 4/10 else 3/10
def payment (U : Cell) (h : Point → Option Point) (s e : Cell) : ℚ :=
  if Eligible star U h s then fee e else 0

def menu (U : Cell) (h : Point → Option Point) (y T Q e : Cell) :=
  (codes T Q).filter fun R => R ⊆ e ∧ Eligible star U h (y \ R)

def qty (U : Cell) (h : Point → Option Point) (y T Q e : Cell) :=
  (menu U h y T Q e).card

lemma amount : (∑ e ∈ star, fee e) = 1 := by
  rw [star,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [fee,show left ≠ lone by decide,show right ≠ lone by decide]

lemma inner (U : Cell) (h : Point → Option Point) (y T Q e : Cell) :
    (∑ R ∈ codes T Q, if R ⊆ e then payment U h (y \ R) e else 0) =
      (qty U h y T Q e:ℚ) * fee e := by
  unfold qty menu payment
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun R _ => ?_
  by_cases he : R ⊆ e <;> simp [he]

lemma bill (U : Cell) (h : Point → Option Point) (y T Q : Cell) :
    10 * load star (payment U h) y T Q =
      ((4*qty U h y T Q lone + 3*qty U h y T Q left + 3*qty U h y T Q right:ℕ):ℚ) := by
  change 10 * (∑ R ∈ codes T Q, ∑ e ∈ star.filter (fun e => R ⊆ e),
    payment U h (y \ R) e) = _
  simp only [sum_filter]
  rw [sum_comm,star,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [inner]
  norm_num [fee,show left ≠ lone by decide,show right ≠ lone by decide]
  ring

variable {U y T Q e R : Cell} {h : Point → Option Point}

lemma mem_menu : R ∈ menu U h y T Q e ↔
    (R ⊆ T ∧ R.Nonempty ∧ Q ⊆ R) ∧ R ⊆ e ∧ Eligible star U h (y \ R) := by
  rw [menu,mem_filter,mem_codes]

lemma data (T : Cell) :
    (T ∩ lone).card + (T ∩ left).card ≤ T.card ∧
    (T ∩ lone).card + (T ∩ right).card ≤ T.card ∧
    (T ∩ left).card + (T ∩ right).card ≤ T.card+2 := by
  have pair (a b : Cell) :
      (T ∩ a).card + (T ∩ b).card ≤ T.card + (a ∩ b).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card (union_subset inter_subset_left inter_subset_left))
      (card_le_card (inter_subset_inter inter_subset_right inter_subset_right))
  have hl := pair lone left
  have hr := pair lone right
  rw [show (lone ∩ left).card = 0 by decide,Nat.add_zero] at hl
  rw [show (lone ∩ right).card = 0 by decide,Nat.add_zero] at hr
  have hc := pair left right
  rw [show (left ∩ right).card = 2 by decide] at hc
  exact ⟨hl,hr,hc⟩

lemma simple (U : Cell) (h : Point → Option Point) (y T e : Cell) :
    qty U h y T ∅ e ≤ 2^(T ∩ e).card-1 := by
  have hs : menu U h y T ∅ e ⊆ codes (T ∩ e) ∅ := by
    intro R hr
    obtain ⟨⟨hT,hn,he⟩,hs,_⟩ := mem_menu.mp hr
    exact mem_codes.mpr ⟨subset_inter hT hs,hn,he⟩
  have hc := card_le_card hs
  rw [card_codes (empty_subset _),slots,card_empty,if_pos rfl] at hc
  exact hc

lemma with_sender (U : Cell) (h : Point → Option Point) (y T Q e : Cell) :
    qty U h y T Q e ≤ 2^((T ∩ e).card-Q.card) := by
  by_cases hs : (menu U h y T Q e).Nonempty
  · have hs' : menu U h y T Q e ⊆ Icc Q (T ∩ e) := by
      intro R hr
      obtain ⟨⟨hT,_,he⟩,hs,_⟩ := mem_menu.mp hr
      exact mem_Icc.mpr ⟨he,subset_inter hT hs⟩
    obtain ⟨R,hr⟩ := hs
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hs' hr)
    have hc := card_le_card hs'
    rw [card_Icc_finset (hl.trans hu)] at hc
    exact hc
  rw [qty,not_nonempty_iff_eq_empty.mp hs,card_empty]
  exact Nat.zero_le _

lemma exclusive (U : Cell) (h : Point → Option Point) (y T : Cell) (hq : Q.Nonempty) :
    qty U h y T Q lone = 0 ∨
      (qty U h y T Q left = 0 ∧ qty U h y T Q right = 0) := by
  have sub (e : Cell) (hne : qty U h y T Q e ≠ 0) : Q ⊆ e := by
    obtain ⟨R,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    exact ((mem_menu.mp hr).1.2.2).trans (mem_menu.mp hr).2.1
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨a,ha⟩ := hq
  have hal := sub _ hn ha
  have z (e : Cell) (hd : Disjoint lone e) : qty U h y T Q e = 0 := by
    by_contra he
    exact disjoint_left.mp hd hal (sub _ he ha)
  exact ⟨z left (by decide),z right (by decide)⟩

end
end FranklFour.High.Twin
