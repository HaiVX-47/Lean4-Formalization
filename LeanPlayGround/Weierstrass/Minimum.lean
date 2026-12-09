import Mathlib
import LeanPlayGround.Weierstrass.Maximum


namespace LeanPlayGround.Weierstrass

theorem exists_minimum
    (a b : ℝ) (f : ℝ → ℝ)
    (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ xmin ∈ Set.Icc a b,
      ∀ x ∈ Set.Icc a b, f xmin ≤ f x := by

  -- Part A: Apply the maximum theorem to the function -f.
  -- Since f is continuous, -f is also continuous on [a,b].
  -- Obtain xmin in [a,b] such that -f(x) ≤ -f(xmin)
  -- for every x in the interval.

  obtain ⟨xmin, hxmin, hmax⟩ :=
    exists_maximum a b (fun x => -f x) hab hf.neg

  -- Part B: Convert the maximum property of -f into
  -- the minimum property of f.
  -- From -f(x) ≤ -f(xmin), we obtain f(xmin) ≤ f(x).
  -- Therefore, xmin is a point where f attains its minimum.

  refine ⟨xmin, hxmin, ?_⟩

  intro x hx
  have h := hmax x hx
  linarith

end LeanPlayGround.Weierstrass
