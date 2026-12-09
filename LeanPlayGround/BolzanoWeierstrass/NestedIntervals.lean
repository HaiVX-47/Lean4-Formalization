import Mathlib
import LeanPlayGround.BolzanoWeierstrass.IntervalBisection

namespace LeanPlayGround.BolzanoWeierstrass

open Filter Topology

  -- Part A: Represent an interval containing sequence terms
  -- at infinitely many indices.
  -- Repeatedly bisect the interval and choose a half that
  -- preserves this property.

structure IntervalState (x : ℕ → ℝ) where
  left : ℝ
  right : ℝ
  left_le_right : left ≤ right
  infiniteIndices : Set.Infinite
    {n : ℕ | x n ∈ Set.Icc left right}

noncomputable def nextInterval
    (x : ℕ → ℝ) (I : IntervalState x) : IntervalState x := by
  classical
  let m : ℝ := (I.left + I.right) / 2
  by_cases hL :
      Set.Infinite {n : ℕ | x n ∈ Set.Icc I.left m}
  · exact
      { left := I.left
        right := m
        left_le_right := by
          dsimp [m]
          linarith [I.left_le_right]
        infiniteIndices := by
          simpa [m] using hL }
  · have hSplit :=
      infinite_terms_in_one_half
        x I.left I.right I.infiniteIndices
    have hR :
        Set.Infinite {n : ℕ | x n ∈ Set.Icc m I.right} := by
      rcases hSplit with hLeft | hRight
      · exact False.elim (hL (by simpa [m] using hLeft))
      · simpa [m] using hRight
    exact
      { left := m
        right := I.right
        left_le_right := by
          dsimp [m]
          linarith [I.left_le_right]
        infiniteIndices := hR }

theorem nextInterval_bounds
    (x : ℕ → ℝ) (I : IntervalState x) :
    I.left ≤ (nextInterval x I).left ∧
    (nextInterval x I).right ≤ I.right := by
  classical
  by_cases hL :
      Set.Infinite {n : ℕ |
        I.left ≤ x n ∧
        x n ≤ (I.left + I.right) / 2}
  · constructor <;>
      simp [nextInterval, hL] <;>
      linarith [I.left_le_right]
  · constructor <;>
      simp [nextInterval, hL] <;>
      linarith [I.left_le_right]

theorem nextInterval_length
    (x : ℕ → ℝ) (I : IntervalState x) :
    (nextInterval x I).right - (nextInterval x I).left =
      (I.right - I.left) / 2 := by
  classical
  by_cases hL :
      Set.Infinite {n : ℕ |
        I.left ≤ x n ∧
        x n ≤ (I.left + I.right) / 2}
  · simp [nextInterval, hL] <;> ring_nf
  · simp [nextInterval, hL] <;> ring_nf

  -- Part B: Recursively construct the nested intervals
  -- I₀, I₁, I₂, ...
  -- Prove that the intervals are nested and that
  -- |Iₙ| = |I₀| / 2ⁿ.

noncomputable def nestedIntervals
    (x : ℕ → ℝ) (I0 : IntervalState x) :
    ℕ → IntervalState x
  | 0 => I0
  | n + 1 => nextInterval x (nestedIntervals x I0 n)

theorem nestedIntervals_bounds
    (x : ℕ → ℝ) (I0 : IntervalState x) (n : ℕ) :
    (nestedIntervals x I0 n).left ≤
        (nestedIntervals x I0 (n + 1)).left ∧
    (nestedIntervals x I0 (n + 1)).right ≤
        (nestedIntervals x I0 n).right := by
  simpa [nestedIntervals] using
    (nextInterval_bounds x (nestedIntervals x I0 n))

theorem nestedIntervals_length
    (x : ℕ → ℝ) (I0 : IntervalState x) (n : ℕ) :
    (nestedIntervals x I0 n).right -
        (nestedIntervals x I0 n).left =
      (I0.right - I0.left) / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
      simp [nestedIntervals]
  | succ n ih =>
      change
        (nextInterval x (nestedIntervals x I0 n)).right -
          (nextInterval x (nestedIntervals x I0 n)).left =
        (I0.right - I0.left) / (2 : ℝ) ^ (n + 1)
      rw [nextInterval_length, ih, pow_succ]
      field_simp <;> ring

  -- Part C: Prove that the interval lengths tend to zero.
  -- Since each interval has half the length of the previous one,
  -- the lengths form a geometric sequence with ratio 1/2.

theorem nestedIntervals_length_tendsto_zero
    (x : ℕ → ℝ) (I0 : IntervalState x) :
    Tendsto
      (fun n : ℕ =>
        (nestedIntervals x I0 n).right -
          (nestedIntervals x I0 n).left)
      atTop (𝓝 0) := by
  have hpow :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
  have hscaled :
      Tendsto
        (fun n : ℕ =>
          (I0.right - I0.left) * (1 / 2 : ℝ) ^ n)
        atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul hpow)
  have hfun :
      (fun n : ℕ =>
        (nestedIntervals x I0 n).right -
          (nestedIntervals x I0 n).left) =
      (fun n : ℕ =>
        (I0.right - I0.left) * (1 / 2 : ℝ) ^ n) := by
    funext n
    rw [nestedIntervals_length, one_div_pow]
    have hne : (2 : ℝ) ^ n ≠ 0 := by
      positivity
    field_simp [hne] <;> ring_nf
  rw [hfun]
  exact hscaled

  -- Part D: Prove that all nested intervals contain a common point.
  -- The left endpoints form a bounded monotone sequence.
  -- Let L be the supremum of the left endpoints and show
  -- that L belongs to every interval.

theorem exists_point_in_all_nestedIntervals
    (x : ℕ → ℝ) (I0 : IntervalState x) :
    ∃ L : ℝ, ∀ n : ℕ,
      L ∈ Set.Icc
        (nestedIntervals x I0 n).left
        (nestedIntervals x I0 n).right := by
  classical
  let a : ℕ → ℝ :=
    fun n => (nestedIntervals x I0 n).left
  let b : ℕ → ℝ :=
    fun n => (nestedIntervals x I0 n).right

  -- Đầu trái tăng dần.
  have ha_mono : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    simpa [a] using
      (nestedIntervals_bounds x I0 n).1

  -- Đầu phải giảm dần.
  have hb_anti : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    simpa [b] using
      (nestedIntervals_bounds x I0 n).2

  -- Mỗi đoạn có đầu trái không vượt đầu phải.
  have hab (n : ℕ) : a n ≤ b n := by
    simpa [a, b] using
      (nestedIntervals x I0 n).left_le_right

  -- Mọi đầu trái đều bị chặn trên bởi đầu phải ban đầu.
  have ha_upper (n : ℕ) : a n ≤ b 0 := by
    exact (hab n).trans (hb_anti (Nat.zero_le n))

  -- Tập hợp các đầu trái bị chặn trên.
  have hBdd : BddAbove (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact ha_upper n

  -- Chọn L là cận trên đúng của tập hợp các đầu trái.
  let L : ℝ := sSup (Set.range a)

  -- Mọi đầu trái đều không vượt L.
  have ha_le_L (n : ℕ) : a n ≤ L := by
    dsimp [L]
    exact le_csSup hBdd ⟨n, rfl⟩

  -- Mọi đầu trái đều không vượt đầu phải của bất kỳ đoạn nào.
  have ha_le_bn (k n : ℕ) : a k ≤ b n := by
    by_cases hkn : k ≤ n
    · exact (ha_mono hkn).trans (hab n)
    · have hnk : n ≤ k := by omega
      exact (hab k).trans (hb_anti hnk)

  -- L không vượt đầu phải của bất kỳ đoạn nào.
  have hL_le_bn (n : ℕ) : L ≤ b n := by
    dsimp [L]
    apply csSup_le
    · exact ⟨a 0, ⟨0, rfl⟩⟩
    · intro y hy
      rcases hy with ⟨k, rfl⟩
      exact ha_le_bn k n

  -- L thuộc tất cả các đoạn.
  refine ⟨L, ?_⟩
  intro n
  apply Set.mem_Icc.mpr
  constructor
  · simpa [a] using ha_le_L n
  · simpa [b] using hL_le_bn n

end LeanPlayGround.BolzanoWeierstrass
