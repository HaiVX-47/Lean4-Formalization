import Mathlib
import LeanPlayGround.BolzanoWeierstrass.NestedIntervals

namespace LeanPlayGround.BolzanoWeierstrass

open Filter Topology

-- Part A: Select a later index.
-- Since the interval contains sequence terms at infinitely many indices,
-- we can always choose an index n > N whose term belongs to the interval.

theorem exists_later_index
    (x : ℕ → ℝ) (I : IntervalState x) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ x n ∈ Set.Icc I.left I.right := by
  obtain ⟨n, hn_mem, hNn⟩ :=
    Set.Infinite.exists_gt I.infiniteIndices N

  refine ⟨n, hNn, ?_⟩
  simpa using hn_mem

-- Part B: Construct the subsequence indices recursively.
-- Choose each index greater than the previous one,
-- while ensuring that the selected term belongs to its corresponding interval.

noncomputable def subsequenceIndices
    (x : ℕ → ℝ) (I0 : IntervalState x) : ℕ → ℕ
  | 0 =>
      Classical.choose (exists_later_index x I0 0)
  | k + 1 =>
      Classical.choose
        (exists_later_index x
          (nestedIntervals x I0 (k + 1))
          (subsequenceIndices x I0 k))

theorem subsequenceIndices_lt_succ
    (x : ℕ → ℝ) (I0 : IntervalState x) (n : ℕ) :
    subsequenceIndices x I0 n <
      subsequenceIndices x I0 (n + 1) := by
  simpa [subsequenceIndices] using
    (Classical.choose_spec
      (exists_later_index x
        (nestedIntervals x I0 (n + 1))
        (subsequenceIndices x I0 n))).1

theorem subsequenceIndices_mem
    (x : ℕ → ℝ) (I0 : IntervalState x) (k : ℕ) :
    x (subsequenceIndices x I0 k) ∈
      Set.Icc
        (nestedIntervals x I0 k).left
        (nestedIntervals x I0 k).right := by
  cases k with
  | zero =>
      simpa [subsequenceIndices, nestedIntervals] using
        (Classical.choose_spec
          (exists_later_index x I0 0)).2
  | succ k =>
      simpa [subsequenceIndices, nestedIntervals] using
        (Classical.choose_spec
          (exists_later_index x
            (nestedIntervals x I0 (k + 1))
            (subsequenceIndices x I0 k))).2

theorem exists_convergent_subsequence
    (x : ℕ → ℝ) (I0 : IntervalState x) :
    ∃ L : ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun k => x (φ k)) atTop (𝓝 L) := by

  -- Part C: Obtain a common point L of all nested intervals.
  -- Since each selected term and L belong to the same interval,
  -- their distance is bounded by the length of that interval.

  obtain ⟨L, hL⟩ :=
    exists_point_in_all_nestedIntervals x I0

  refine ⟨L, subsequenceIndices x I0,
    ?_, ?_⟩

  · exact strictMono_nat_of_lt_succ
      (subsequenceIndices_lt_succ x I0)

  · have hdist (n : ℕ) :
        dist (x (subsequenceIndices x I0 n)) L ≤
          (nestedIntervals x I0 n).right -
            (nestedIntervals x I0 n).left := by
      have hx := subsequenceIndices_mem x I0 n
      rcases Set.mem_Icc.mp hx with ⟨hxleft, hxright⟩
      rcases Set.mem_Icc.mp (hL n) with ⟨hLleft, hLright⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith

    -- Part D: Prove convergence using the distance bound.
    -- The interval lengths tend to zero, so the distance
    -- between each selected term and L also tends to zero.

    apply Metric.tendsto_atTop.2
    intro ε hε

    have hEventually :
        ∀ᶠ n : ℕ in atTop,
          (nestedIntervals x I0 n).right -
            (nestedIntervals x I0 n).left < ε := by
      filter_upwards [
        (nestedIntervals_length_tendsto_zero x I0).eventually
          (Iio_mem_nhds hε)
      ] with n hn
      exact hn

    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventually
    refine ⟨N, ?_⟩
    intro n hn
    exact lt_of_le_of_lt (hdist n) (hN n hn)

end LeanPlayGround.BolzanoWeierstrass
