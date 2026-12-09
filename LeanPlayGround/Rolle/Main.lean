import Mathlib
import LeanPlayGround.Weierstrass.Main
import LeanPlayGround.Fermat.Main
import LeanPlayGround.Rolle.LocalExtremum

namespace LeanPlayGround.Rolle

open Filter Topology

theorem rolle
    (a b : ℝ) (f : ℝ → ℝ)
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hend : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  classical

  by_cases hconst : ∀ x ∈ Set.Icc a b, f x = f a

  -- Part A: Handle the constant-function case.
  -- Choose the midpoint c of [a,b], which lies strictly inside
  -- the interval. Since f is constant on [a,b], c is a local
  -- maximum. Fermat's theorem then gives deriv f c = 0.

  · let c : ℝ := (a + b) / 2
    have hc : c ∈ Set.Ioo a b := by
      dsimp [c]
      constructor <;> linarith

    have hcIcc : c ∈ Set.Icc a b :=
      Set.Ioo_subset_Icc_self hc

    have hmax : ∀ x ∈ Set.Icc a b, f x ≤ f c := by
      intro x hx
      rw [hconst x hx, hconst c hcIcc]

    have hlocal : IsLocalMax f c :=
      global_max_on_Icc_isLocalMax hmax hc

    have hderiv : HasDerivAt f (deriv f c) c :=
      (hdiff c hc).hasDerivAt

    have hz : deriv f c = 0 :=
      LeanPlayGround.Fermat.derivative_eq_zero_at_local_max hlocal hderiv

    exact ⟨c, hc, hz⟩

  -- Part B: Handle the nonconstant-function case.
  -- Choose a point y in [a,b] where f(y) differs from f(a).
  -- Since f(a) = f(b), either f(y) > f(a) or f(y) < f(a).
  -- We consider these two cases separately.

  · push Not at hconst
    obtain ⟨y, hy, hyne⟩ := hconst

    by_cases hgreater : f a < f y

    -- Part B1: If f(y) > f(a), the maximum is attained
    -- at an interior point. The maximum cannot occur at a or b,
    -- because both endpoints have value f(a). Thus the maximum
    -- point is a local maximum, and Fermat's theorem applies.

    · obtain ⟨xmax, hxmax, hmax⟩ :=
        LeanPlayGround.Weierstrass.exists_maximum
          a b f (le_of_lt hab) hcont

      have hyMax : f y ≤ f xmax := hmax y hy

      have hxNotA : xmax ≠ a := by
        intro heq
        subst xmax
        exact (not_le_of_gt hgreater) hyMax

      have hxNotB : xmax ≠ b := by
        intro heq
        subst xmax
        have hyMax' : f y ≤ f a := by
          rw [hend]
          exact hyMax
        exact (not_le_of_gt hgreater) hyMax'

      rcases Set.mem_Icc.mp hxmax with ⟨hleftLe, hrightLe⟩

      have hleft : a < xmax :=
        lt_of_le_of_ne hleftLe (Ne.symm hxNotA)

      have hright : xmax < b :=
        lt_of_le_of_ne hrightLe hxNotB

      have hxIoo : xmax ∈ Set.Ioo a b :=
        Set.mem_Ioo.mpr ⟨hleft, hright⟩

      have hlocal : IsLocalMax f xmax :=
        global_max_on_Icc_isLocalMax hmax hxIoo

      have hderiv : HasDerivAt f (deriv f xmax) xmax :=
        (hdiff xmax hxIoo).hasDerivAt

      have hz : deriv f xmax = 0 :=
        LeanPlayGround.Fermat.derivative_eq_zero_at_local_max hlocal hderiv

      exact ⟨xmax, hxIoo, hz⟩

    -- Part B2: If f(y) < f(a), the minimum is attained
    -- at an interior point. The minimum cannot occur at either
    -- endpoint, since both endpoint values equal f(a). Therefore,
    -- the minimum point is a local minimum, and Fermat's theorem
    -- gives a point where the derivative is zero.

    · have hless : f y < f a :=
        lt_of_le_of_ne (le_of_not_gt hgreater) hyne

      obtain ⟨xmin, hxmin, hmin⟩ :=
        LeanPlayGround.Weierstrass.exists_minimum
          a b f (le_of_lt hab) hcont

      have hyMin : f xmin ≤ f y := hmin y hy

      have hxNotA : xmin ≠ a := by
        intro heq
        subst xmin
        exact (not_le_of_gt hless) hyMin

      have hxNotB : xmin ≠ b := by
        intro heq
        subst xmin
        have hmin' : f a ≤ f y := by
          calc
            f a = f b := hend
            _ ≤ f y := hyMin
        exact (not_le_of_gt hless) hmin'

      rcases Set.mem_Icc.mp hxmin with ⟨hleftLe, hrightLe⟩

      have hleft : a < xmin :=
        lt_of_le_of_ne hleftLe (Ne.symm hxNotA)

      have hright : xmin < b :=
        lt_of_le_of_ne hrightLe hxNotB

      have hxIoo : xmin ∈ Set.Ioo a b :=
        Set.mem_Ioo.mpr ⟨hleft, hright⟩

      have hlocal : IsLocalMin f xmin :=
        global_min_on_Icc_isLocalMin hmin hxIoo

      have hderiv : HasDerivAt f (deriv f xmin) xmin :=
        (hdiff xmin hxIoo).hasDerivAt

      have hz : deriv f xmin = 0 :=
        LeanPlayGround.Fermat.derivative_eq_zero_at_local_min hlocal hderiv

      exact ⟨xmin, hxIoo, hz⟩

end LeanPlayGround.Rolle
