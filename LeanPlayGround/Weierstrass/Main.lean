import Mathlib
import LeanPlayGround.Weierstrass.Maximum
import LeanPlayGround.Weierstrass.Minimum

namespace LeanPlayGround.Weierstrass

theorem weierstrass
    (a b : ℝ) (f : ℝ → ℝ)
    (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ xmin ∈ Set.Icc a b,
      ∀ x ∈ Set.Icc a b, f xmin ≤ f x) ∧
    (∃ xmax ∈ Set.Icc a b,
      ∀ x ∈ Set.Icc a b, f x ≤ f xmax) := by

  -- Part A: Split the goal into two subgoals:
  -- prove that f attains its minimum and its maximum on [a,b].

  constructor

  -- Part B: Use the previously proved minimum theorem.
  -- Obtain xmin in [a,b] such that f(xmin) ≤ f(x)
  -- for every x in the interval.

  · exact exists_minimum a b f hab hf

  -- Part C: Use the previously proved maximum theorem.
  -- Obtain xmax in [a,b] such that f(x) ≤ f(xmax)
  -- for every x in the interval.

  · exact exists_maximum a b f hab hf

end LeanPlayGround.Weierstrass
