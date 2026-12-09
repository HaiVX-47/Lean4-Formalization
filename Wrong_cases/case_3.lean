import Mathlib

theorem misleading_maximum (f : ℝ → ℝ) :
    ∀ y : ℝ, ∃ x : ℝ, f y ≤ f x := by
  intro y
  exact ⟨y, le_refl (f y)⟩

#print axioms misleading_maximum
