import Mathlib

namespace LeanPlayGround.Fermat

theorem derivative_eq_zero_at_local_max
    {f : ℝ → ℝ} {c f' : ℝ}
    (hmax : IsLocalMax f c)
    (hderiv : HasDerivAt f f' c) :
    f' = 0 := by

  -- Part A: Use the local maximum condition and the existence of
  -- the derivative at c. Fermat's theorem implies that the
  -- derivative must be zero at a local maximum.

  exact hmax.hasDerivAt_eq_zero hderiv

theorem derivative_eq_zero_at_local_min
    {f : ℝ → ℝ} {c f' : ℝ}
    (hmin : IsLocalMin f c)
    (hderiv : HasDerivAt f f' c) :
    f' = 0 := by

  -- Part A: Use the local minimum condition and the existence of
  -- the derivative at c. The same theorem applies to a local
  -- minimum, so the derivative must also be zero.

  exact hmin.hasDerivAt_eq_zero hderiv

end LeanPlayGround.Fermat
