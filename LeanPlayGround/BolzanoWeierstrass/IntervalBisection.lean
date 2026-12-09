import Mathlib

namespace LeanPlayGround.BolzanoWeierstrass

theorem infinite_terms_in_one_half
    (x : ℕ → ℝ) (a b : ℝ)
    (hInf : Set.Infinite {n : ℕ | x n ∈ Set.Icc a b}) :
    Set.Infinite {n : ℕ | x n ∈ Set.Icc a ((a + b) / 2)} ∨
    Set.Infinite {n : ℕ | x n ∈ Set.Icc ((a + b) / 2) b} := by
  classical

  -- Part A: Define the midpoint and the index sets.
  -- S contains indices whose terms lie in [a, b].
  -- leftHalf and rightHalf contain indices in the two halves.

  let m : ℝ := (a + b) / 2
  let s : Set ℕ := {n | x n ∈ Set.Icc a b}
  let leftHalf : Set ℕ := {n | x n ∈ Set.Icc a m}
  let rightHalf : Set ℕ := {n | x n ∈ Set.Icc m b}

  have hInfS : s.Infinite := by
    simpa [s] using hInf

  -- Part B: Assume both halves contain terms at only finitely many indices.
  -- Derive that both index sets are finite.

  by_contra hNot

  have hLeftNotInfinite : ¬ leftHalf.Infinite := by
    intro h
    exact hNot (Or.inl (by simpa [leftHalf, m] using h))

  have hRightNotInfinite : ¬ rightHalf.Infinite := by
    intro h
    exact hNot (Or.inr (by simpa [rightHalf, m] using h))

  have hLeftFinite : leftHalf.Finite := by
    by_contra h
    exact hLeftNotInfinite h

  have hRightFinite : rightHalf.Finite := by
    by_contra h
    exact hRightNotInfinite h

  -- Part C: Every index in the original interval belongs to at least one half.
  -- The union of two finite sets is finite, so S would also be finite.
  -- This contradicts the assumption that S is infinite.

  have hCover : s ⊆ leftHalf ∪ rightHalf := by
    intro n hn
    change x n ∈ Set.Icc a b at hn
    rcases Set.mem_Icc.mp hn with ⟨hna, hnb⟩
    by_cases hmid : x n ≤ m
    · apply Set.mem_union_left
      change x n ∈ Set.Icc a m
      exact Set.mem_Icc.mpr ⟨hna, hmid⟩
    · apply Set.mem_union_right
      change x n ∈ Set.Icc m b
      exact Set.mem_Icc.mpr ⟨le_of_lt (lt_of_not_ge hmid), hnb⟩

  have hUnionFinite : (leftHalf ∪ rightHalf).Finite :=
    hLeftFinite.union hRightFinite

  have hSFinite : s.Finite := hUnionFinite.subset hCover
  exact hInfS hSFinite

end LeanPlayGround.BolzanoWeierstrass
