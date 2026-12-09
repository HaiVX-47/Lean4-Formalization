import Mathlib
import LeanPlayGround.BolzanoWeierstrass.Main

namespace LeanPlayGround.Weierstrass

open Filter Topology


theorem continuousOn_Icc_bounded
    (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ C := by
  classical

  -- Part A: Assume that f is unbounded on [a, b].
  -- Construct a sequence u(n) in [a, b] such that |f(u(n))| > n.
  -- Since every u(n) belongs to the bounded interval [a, b],
  -- the sequence u is also bounded.

  by_contra hnotBounded
  push Not at hnotBounded

  let u : ℕ → ℝ :=
    fun n => Classical.choose (hnotBounded (n : ℝ))

  have hu_mem (n : ℕ) :
      u n ∈ Set.Icc a b := by
    dsimp [u]
    exact (Classical.choose_spec
      (hnotBounded (n : ℝ))).1

  have hu_large (n : ℕ) :
      (n : ℝ) < |f (u n)| := by
    dsimp [u]
    exact (Classical.choose_spec
      (hnotBounded (n : ℝ))).2

  have hseqBounded :
      ∃ C : ℝ, ∀ n : ℕ, |u n| ≤ C := by
    refine ⟨max |a| |b|, ?_⟩
    intro n
    rcases Set.mem_Icc.mp (hu_mem n) with ⟨han, hnb⟩
    apply abs_le.mpr
    constructor
    · have ha_lower : -max |a| |b| ≤ a :=
        (abs_le.mp (le_max_left (abs a) (abs b))).1
      linarith
    · have hb_upper : b ≤ max |a| |b| :=
        (abs_le.mp (le_max_right (abs a) (abs b))).2
      linarith

  -- Part B: Apply Bolzano–Weierstrass to the bounded sequence u.
  -- Obtain a convergent subsequence u(φ(n)) -> L.
  -- Since [a, b] is closed and every selected term belongs to [a, b],
  -- the limit L also belongs to [a, b].

  obtain ⟨L, φ, hφ, hconv⟩ :=
    LeanPlayGround.BolzanoWeierstrass.bolzano_weierstrass
      u hseqBounded

  have hLmem : L ∈ Set.Icc a b := by
    exact isClosed_Icc.mem_of_tendsto hconv
      (Filter.Eventually.of_forall
        (fun n => hu_mem (φ n)))

  -- Part C: Use the continuity of f at L.
  -- Since u(φ(n)) converges to L and all selected terms lie in [a, b],
  -- the sequence f(u(φ(n))) converges to f(L).

  have hfL : ContinuousWithinAt f (Set.Icc a b) L :=
    hf.continuousWithinAt hLmem

  have hconvWithin :
      Tendsto (fun n : ℕ => u (φ n))
        atTop (𝓝[Set.Icc a b] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun n : ℕ => u (φ n))
      hconv
      (Filter.Eventually.of_forall
        (fun n => hu_mem (φ n)))

  have hcont :
      Tendsto (fun n : ℕ => f (u (φ n)))
        atTop (𝓝 (f L)) :=
    hfL.tendsto.comp hconvWithin

  -- Part D: Derive a contradiction.
  -- Since the sequence of function values converges to f(L),
  -- its distance from f(L) is eventually smaller than 1.

  have hdistEventually :
      ∀ᶠ n : ℕ in atTop,
        dist (f (u (φ n))) (f L) < 1 := by
    apply Filter.eventually_atTop.2
    exact (Metric.tendsto_atTop.1 hcont) 1 (by norm_num)

  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 hdistEventually

  have hidx (n : ℕ) : n ≤ φ n := by
    induction n with
    | zero =>
        exact Nat.zero_le _
    | succ n ih =>
        apply Nat.succ_le_of_lt
        exact lt_of_le_of_lt ih
          (hφ (Nat.lt_succ_self n))

  have hlarge (n : ℕ) :
      (n : ℝ) < |f (u (φ n))| := by
    have hcast : (n : ℝ) ≤ (φ n : ℝ) := by
      exact_mod_cast hidx n
    exact lt_of_le_of_lt hcast
      (hu_large (φ n))

  obtain ⟨K, hK⟩ := exists_nat_gt (|f L| + 1)

  let k : ℕ := max N K

  have hkN : N ≤ k := by
    dsimp [k]
    exact le_max_left _ _

  have hkK : K ≤ k := by
    dsimp [k]
    exact le_max_right _ _

  have hkLarge : |f L| + 1 < (k : ℝ) := by
    have hKk : (K : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hkK
    exact lt_of_lt_of_le hK hKk

  have hdist := hN k hkN
  rw [Real.dist_eq] at hdist

  have htriangle :
      |(f (u (φ k)) - f L) + f L| ≤
        |f (u (φ k)) - f L| + |f L| := by
    apply abs_le.mpr
    constructor
    · have h1 :
          -|f (u (φ k)) - f L| ≤
            f (u (φ k)) - f L :=
        neg_abs_le _
      have h2 : -|f L| ≤ f L :=
        neg_abs_le _
      linarith
    · have h1 :
          f (u (φ k)) - f L ≤
            |f (u (φ k)) - f L| :=
        le_abs_self _
      have h2 : f L ≤ |f L| :=
        le_abs_self _
      linarith

  have hupper :
      |f (u (φ k))| < |f L| + 1 := by
    calc
      |f (u (φ k))| =
          |(f (u (φ k)) - f L) + f L| := by
            congr 1 <;> ring
      _ ≤ |f (u (φ k)) - f L| + |f L| :=
        htriangle
      _ < 1 + |f L| := by
        linarith
      _ = |f L| + 1 := by
        ring

  linarith [hlarge k, hkLarge]

end LeanPlayGround.Weierstrass
