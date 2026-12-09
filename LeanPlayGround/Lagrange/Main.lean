import Mathlib
import LeanPlayGround.Rolle.Main

namespace LeanPlayGround.Lagrange

theorem lagrange_mean_value_theorem
    (a b : ℝ) (f : ℝ → ℝ)
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ Set.Ioo a b,
      deriv f c = (f b - f a) / (b - a) := by

  -- Part A: Define an auxiliary function with equal endpoint values.

  let g : ℝ → ℝ :=
    (fun x => (b - a) * f x) -
    (fun x => (f b - f a) * x)

  have hgcont : ContinuousOn g (Set.Icc a b) := by
    dsimp [g]
    fun_prop

  have hgdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ g x := by
    intro x hx
    dsimp [g]
    fun_prop

  have hend : g a = g b := by
    dsimp [g]
    ring

  -- Part B: Apply Rolle's theorem to the auxiliary function.

  obtain ⟨c, hc, hzero⟩ :=
    LeanPlayGround.Rolle.rolle a b g hab hgcont hgdiff hend

  -- Part C: Compute the derivative of the auxiliary function at c.

  have hfAt : HasDerivAt f (deriv f c) c :=
    (hdiff c hc).hasDerivAt

  have hgAt : HasDerivAt g
      ((b - a) * deriv f c - (f b - f a)) c := by
    simpa [g] using
      (HasDerivAt.const_mul (b - a) hfAt).sub
        (HasDerivAt.const_mul (f b - f a) (hasDerivAt_id c))

  have hformula :
      deriv g c = (b - a) * deriv f c - (f b - f a) :=
    hgAt.deriv

  -- Part D: Rearrange g'(c) = 0 to obtain the Lagrange formula.

  have hmul : (b - a) * deriv f c = f b - f a := by
    rw [hformula] at hzero
    linarith

  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)

  have hresult :
      deriv f c = (f b - f a) / (b - a) := by
    apply (eq_div_iff_mul_eq hba).2
    nlinarith [hmul]

  exact ⟨c, hc, hresult⟩

end LeanPlayGround.Lagrange
