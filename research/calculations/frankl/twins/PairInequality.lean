import PairSum

/-!
# A four-cell inequality for paired generators
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

lemma bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases v : p
  · rw [yes v,yes (h v)]
  rw [no v]
  exact (bit_mem _).1

lemma low_side {J Q Y V Z : Prop} (qj : Q → J) (zy : Z → Y) (vq : V → Q) :
    0 ≤ 2 - 2 * bit V + bit Y * bit J + bit Z * (-2 + bit Q) := by
  by_cases q : Q
  · rw [yes q,yes (qj q)]
    have zy' := bit_mono zy
    have v := bit_mem V
    omega
  rw [no q,no (mt vq q)]
  have hy := mul_nonneg (bit_mem Y).1 (bit_mem J).1
  have z := bit_mem Z
  omega

lemma pay {I J P Q X Y W U V R Z : Prop}
    (pi : P → I) (qj : Q → J)
    (ui : U → I) (uj : U → J)
    (vq : V → Q) (rp : R → P)
    (vx : V → X) (ry : R → Y)
    (zx : Z → X) (zy : Z → Y)
    (wu : U → ¬W) (wv : V → ¬W) (wr : R → ¬W) (wz : Z → ¬W) :
    0 ≤ 2 + bit U * (-2) + (bit X * bit I + bit V * (-2 + bit I)) +
      (bit Y * bit J + bit R * (-2 + bit J)) +
      (bit W * (-2 + bit P + bit Q) + bit Z * (-2 + bit P + bit Q)) := by
  by_cases w : W
  · rw [yes w,no (fun u ↦ wu u w),no (fun v ↦ wv v w),
        no (fun r ↦ wr r w),no (fun z ↦ wz z w)]
    have i := mul_nonneg (bit_mem X).1 (bit_mem I).1
    have j := mul_nonneg (bit_mem Y).1 (bit_mem J).1
    have p := bit_mem P
    have q := bit_mem Q
    omega
  rw [no w,zero_mul,zero_add]
  by_cases i : I
  · by_cases j : J
    · rw [yes i,yes j]
      have a := bit_mono vx
      have b := bit_mono ry
      have l := bit_mono vq
      have r := bit_mono rp
      have d := bit_mono zy
      have e := bit_mono zx
      have f := bit_mem U
      by_cases z : Z
      · rw [yes z] at d e ⊢
        omega
      rw [no z]
      omega
    have q := mt qj j
    rw [no j,no q,no (mt uj j),no (mt vq q)]
    linarith only [low_side pi zx rp]
  have p := mt pi i
  rw [no i,no p,no (mt ui i),no (mt rp p)]
  linarith only [low_side qj zy vq]

end
end FranklTwin

#print axioms FranklTwin.pay
