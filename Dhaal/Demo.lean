import Dhaal
open India

-- Lean is a calculator

#eval taxWithCess 1200000      -- 0
#eval taxWithCess 1200001      -- 26/25, i.e. ₹1.04
#eval taxWithCess 1270000      -- 72800

-- Curry–Howard warm-up

-- implication is a function
example (P Q : Prop) : P → (Q → P) :=
  fun p _ => p

-- `∧` is a pair
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  exact ⟨hp, hq⟩

-- `∃` is a pair: witness + evidence
example : ∃ n : ℕ, n > 3 := by
  use 4
  norm_num

-- "Earn ₹1 more, pay ₹1.04 more"
theorem one_rupee_cliff :
    ∃ x y : ℚ, x ≤ y ∧ y - x < taxWithCess y - taxWithCess x := by
  sorry

-- ₹13L is not a cliff: income +₹1,00,000, tax only +₹78,000
theorem not_a_cliff :
    ∃ x y : ℚ, x ≤ y ∧ y - x < taxWithCess y - taxWithCess x := by
  use 1200000, 1300000
  tax_norm -- sorry

-- general theorems

-- the cess amplifies any positive tax
theorem cess_amplifies {t c : ℚ} (ht : 0 < t) (hc : 0 < c) :
    t < (1 + c) * t := by
  sorry

-- above the threshold, marginal relief caps the tax at x − T
theorem relief_cap {base : ℚ → ℚ} {T R x : ℚ} (hx : T < x) :
    Dhaal.taxAfterRebate base T R x ≤ x - T := by
  sorry

-- every step from T to T + d, with 0 < d ≤ base T, is a cliff
theorem cliff_anywhere {base : ℚ → ℚ} {T R c d : ℚ}
    (hmono : ∀ a b, a ≤ b → base a ≤ base b)
    (hTR : base T ≤ R)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdT : d ≤ base T) :
    (T + d) - T < Dhaal.taxWithCess c base T R (T + d) - Dhaal.taxWithCess c base T R T := by
  have hgt : T < T + d := by linarith
  have hb := hmono T (T + d) (le_of_lt hgt) -- base T ≤ base (T + d)
  sorry

-- what does a proof rely on?
#print axioms one_rupee_cliff
#print axioms not_a_cliff
