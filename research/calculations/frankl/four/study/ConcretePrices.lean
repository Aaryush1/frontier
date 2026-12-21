import study.TableBranches
import minor.TwinPrices
import aggregate.LinearTriple

/-! Prices for each refined canonical star on nine labels. -/
namespace FranklFour.High

theorem concrete_prices {S : Finset Cell} {U : Cell} {h : Point → Option Point}
    (hs : concrete S) (hu : Marked S U h) : ∃ W, Prices S U h W := by
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Tab.shape00 hu
  · exact Tab.shape01 hu
  · exact linear02 U h hu
  · exact linear03 U h hu
  · exact linear04 U h hu
  · exact linear05 U h hu
  · exact Tab.shape06 hu
  · exact disjoint_nine U h
  · exact fork_eight U h hu
  · exact twin_seven U h hu
  · exact linear_seven U h hu
  · exact Tab.shape11 hu
  · exact linear_six U h hu
  · exact Tab.shape13 hu
  exact Tab.shape14 hu

end FranklFour.High

#print axioms FranklFour.High.Tab.pass11A
#print axioms FranklFour.High.Tab.pass13B
#print axioms FranklFour.High.Tab.enc_injective
#print axioms FranklFour.High.Tab.sets_mem
#print axioms FranklFour.High.Tab.good_trace
#print axioms FranklFour.High.Tab.good_output
#print axioms FranklFour.High.Tab.each_cost
#print axioms FranklFour.High.Tab.numeric_cost
#print axioms FranklFour.High.Tab.integer_cap
#print axioms FranklFour.High.Tab.sound
#print axioms FranklFour.High.Tab.shape11
#print axioms FranklFour.High.concrete_prices
