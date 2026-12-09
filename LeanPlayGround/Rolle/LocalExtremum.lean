import Mathlib

namespace LeanPlayGround.Rolle

open Filter Topology

theorem global_max_on_Icc_isLocalMax
    {a b c : ℝ} {f : ℝ → ℝ}
    (hmax : ∀ x ∈ Set.Icc a b, f x ≤ f c)
    (hc : c ∈ Set.Ioo a b) :
    IsLocalMax f c := by

  -- Part A: Express the local maximum condition as an inequality
  -- that holds for all x sufficiently close to c.

  change ∀ᶠ x : ℝ in 𝓝 c, f x ≤ f c

  -- Part B: Since c lies inside (a,b), the open interval
  -- provides a neighbourhood of c. Every point in this
  -- neighbourhood also belongs to the closed interval [a,b].

  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx

  -- Part C: Apply the global maximum property on [a,b]
  -- to show that f x ≤ f c in this neighbourhood.

  exact hmax x (Set.mem_Icc.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩)

theorem global_min_on_Icc_isLocalMin
    {a b c : ℝ} {f : ℝ → ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, f c ≤ f x)
    (hc : c ∈ Set.Ioo a b) :
    IsLocalMin f c := by

  -- Part A: Express the local minimum condition as an inequality
  -- that holds for all x sufficiently close to c.

  change ∀ᶠ x : ℝ in 𝓝 c, f c ≤ f x

  -- Part B: Since c lies inside (a,b), the open interval
  -- provides a neighbourhood of c. Every point in this
  -- neighbourhood also belongs to the closed interval [a,b].

  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx

  -- Part C: Apply the global minimum property on [a,b]
  -- to show that f c ≤ f x in this neighbourhood.

  exact hmin x (Set.mem_Icc.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩)

end LeanPlayGround.Rolle
