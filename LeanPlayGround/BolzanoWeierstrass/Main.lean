import Mathlib
import LeanPlayGround.BolzanoWeierstrass.Subsequence

namespace LeanPlayGround.BolzanoWeierstrass

open Filter Topology


theorem bolzano_weierstrass
    (x : ℕ → ℝ)
    (hbounded : ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C) :
    ∃ L : ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun k => x (φ k)) atTop (𝓝 L) := by

  -- Part A: Obtain a bound for the sequence and place
  -- every term inside the closed interval [-C, C].

  obtain ⟨C, hC⟩ := hbounded

  -- C không âm.
  have hC_nonneg : 0 ≤ C :=
    le_trans (abs_nonneg (x 0)) (hC 0)

  have hmem (n : ℕ) :
      x n ∈ Set.Icc (-C) C := by
    apply Set.mem_Icc.mpr
    exact abs_le.mp (hC n)

  -- Part B: Show that infinitely many indices belong to the interval.
  -- Construct the initial interval state for the nested-interval method.

  have hIndices :
      Set.Infinite {n : ℕ | x n ∈ Set.Icc (-C) C} := by

    have hSet :
        {n : ℕ | x n ∈ Set.Icc (-C) C} = Set.univ := by
      ext n
      constructor
      · intro _
        exact Set.mem_univ n
      · intro _
        change x n ∈ Set.Icc (-C) C
        exact hmem n

    rw [hSet]
    exact Set.infinite_univ

  -- Xây dựng đoạn ban đầu I₀.
  let I0 : IntervalState x :=
    { left := -C
      right := C
      left_le_right := by
        linarith [hC_nonneg]
      infiniteIndices := hIndices }

  -- Part C: Apply the previously proved theorem to obtain
  -- a convergent subsequence of the bounded sequence.

  exact exists_convergent_subsequence x I0

end LeanPlayGround.BolzanoWeierstrass
