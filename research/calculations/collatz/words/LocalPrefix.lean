import OrdinaryPrefix

/-!
# Prefix asymptotics on moving observation windows

If the number of starting positions grows faster than the block length,
the factor count divided by the block length tends to infinity. This is
uniform in varying initial states with linearly many bits. The observation
can start at any offset with a controlled state, in particular at offsets
at most a constant times the block length.
-/

namespace CollatzAlphabet
open Finset Filter CollatzVisits CollatzConjecture

lemma extend_observation (y : ℕ → Bool) (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    prefixCount y n a ≤ prefixCount y n b :=
  card_le_card (image_mono (Rauzy.word y n) (range_mono h))

variable {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool}

theorem PrefixGrowth.local_growth (h : PrefixGrowth f seq)
    {α : Type} {l : Filter α} {x n m : α → ℕ} {J : ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto (fun i => (m i:ℝ) / n i) l atTop)
    (hx : ∀ᶠ i in l, x i ≤ 2^(J*n i))
    (hi : ∀ᶠ i in l, Set.InjOn (fun t : ℕ => f^[t] (x i)) (Set.Iic (m i))) :
    Tendsto (fun i => (prefixCount (seq (x i)) (n i) (m i) : ℝ) / n i) l atTop := by
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨C,hC⟩ := exists_nat_gt c
  obtain ⟨R,n₀,_,hh⟩ := h C J
  filter_upwards [hn.eventually (eventually_ge_atTop n₀),hn.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_ge_atTop (R:ℝ)),hx,hi] with i hin hp hR hxi hii
  have hp' : (0:ℝ) < n i := by exact_mod_cast hp
  have hiR : R*n i ≤ m i := by exact_mod_cast (le_div_iff₀ hp').mp hR
  have he := hh (n i) hin (x i) hxi (hii.mono (Set.Iic_subset_Iic.mpr hiR))
  have hb := he.trans_le (extend_observation _ _ hiR)
  exact hC.le.trans ((le_div_iff₀ hp').mpr (by exact_mod_cast hb.le))

def WindowGrowth (f : ℕ → ℕ) (seq : ℕ → ℕ → Bool) : Prop :=
  ∀ C J : ℕ, ∃ R n₀ : ℕ, 1 ≤ R ∧ ∀ n ≥ n₀, ∀ x ≤ 2^(J*n),
    ∀ a ≤ J*n, ∀ m ≥ R*n, Set.InjOn (fun t : ℕ => f^[t] x) (Set.Icc a (a+m)) →
      C*n < prefixCount (fun i => seq x (a+i)) n m

lemma window_state (hf : ∀ x, f x ≤ 4*x) {x a J n : ℕ}
    (hx : x ≤ 2^(J*n)) (ha : a ≤ J*n) : f^[a] x ≤ 2^((3*J)*n) := by
  have hu (i : ℕ) : f^[i] x ≤ 2^(2*i)*x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',Nat.mul_succ,pow_add,mul_comm _ ((2:ℕ)^2),mul_assoc]
      exact (hf _).trans (Nat.mul_le_mul_left _ ih)
  apply (hu a).trans
  apply (Nat.mul_le_mul_left _ hx).trans
  rw [← pow_add,mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem PrefixGrowth.windows (h : PrefixGrowth f seq) (hf : ∀ x, f x ≤ 4*x)
    (hseq : ∀ x a i, seq (f^[a] x) i = seq x (a+i)) : WindowGrowth f seq := by
  intro C J
  obtain ⟨R,n₀,hR,hh⟩ := h C (3*J)
  refine ⟨R,n₀,hR,?_⟩
  intro n hn x hx a ha m hm hi
  have hs : Set.InjOn (fun t : ℕ => f^[t] (f^[a] x)) (Set.Iic (R*n)) := by
    have hmem (i : ℕ) (h : i ∈ Set.Iic (R*n)) : i+a ∈ Set.Icc a (a+m) := by
      rw [Set.mem_Iic] at h
      exact ⟨by omega,by omega⟩
    intro i hi' j hj' he
    suffices i+a = j+a by omega
    apply hi (hmem i hi') (hmem j hj')
    simpa only [Function.iterate_add_apply] using he
  rw [← show seq (f^[a] x) = (fun i => seq x (a+i)) from funext (hseq x a)]
  exact (hh n hn _ (window_state hf hx ha) hs).trans_le (extend_observation _ _ hm)

theorem PrefixGrowth.shortcut_windows (h : PrefixGrowth T bits) : WindowGrowth T bits := by
  apply h.windows
  · intro x
    by_cases he : x = 0
    · simp [T,he]
    unfold T
    split <;> omega
  exact fun x a i => (bits_at x a i).symm

theorem PrefixGrowth.ordinary_windows (h : PrefixGrowth collatzStep ordinaryBits) :
    WindowGrowth collatzStep ordinaryBits := by
  apply h.windows
  · intro x
    by_cases he : x = 0
    · simp [collatzStep,he]
    unfold collatzStep
    split <;> omega
  intro x a i
  rw [ordinaryBits,ordinaryBits,Nat.add_comm a i,Function.iterate_add_apply]

end CollatzAlphabet
