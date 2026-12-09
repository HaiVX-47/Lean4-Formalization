import Mathlib

theorem impossible_hypothesis
    (x : ℝ) (h : x ^ 2 < 0) :
    (1 : ℕ) = 2 := by
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hFalse : False := by
    linarith
  exact False.elim hFalse
