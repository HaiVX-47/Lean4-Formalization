import Mathlib
import LeanPlayGround.Weierstrass.Boundedness
import LeanPlayGround.BolzanoWeierstrass.Main


namespace LeanPlayGround.Weierstrass

open Filter Topology


theorem exists_maximum
    (a b : ℝ) (f : ℝ → ℝ)
    (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ xmax ∈ Set.Icc a b,
      ∀ x ∈ Set.Icc a b, f x ≤ f xmax := by
  classical

  -- Part A: Establish an upper bound for the image of f.
  -- The Boundedness theorem gives |f(x)| ≤ C for every x in [a,b].
  -- The image is nonempty because a belongs to [a,b].
  -- Define M as the supremum of the image f([a,b]).
  -- Hence, f(x) ≤ M for every x in the interval.

  obtain ⟨C, hC⟩ := continuousOn_Icc_bounded a b f hf

  have hvalues_nonempty : (f '' Set.Icc a b).Nonempty := by
    refine ⟨f a, ?_⟩
    exact ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩

  have hvalues_bdd : BddAbove (f '' Set.Icc a b) := by
    refine ⟨C, ?_⟩
    intro y hy
    change ∃ x ∈ Set.Icc a b, f x = y at hy
    rcases hy with ⟨x, hx, hxy⟩
    rw [← hxy]
    exact (abs_le.mp (hC x hx)).2

  let M : ℝ := sSup (f '' Set.Icc a b)

  have hM_upper (x : ℝ) (hx : x ∈ Set.Icc a b) : f x ≤ M := by
    dsimp [M]
    exact le_csSup hvalues_bdd ⟨x, hx, rfl⟩

  -- Part B: Construct a sequence whose function values approach M.
  -- Since M is the least upper bound, for every n we can choose
  -- u(n) in [a,b] such that M - (1/2)^n < f(u(n)) ≤ M.
  -- As (1/2)^n tends to zero, the sequence f(u(n)) converges to M.

  have hselect (n : ℕ) :
      ∃ x ∈ Set.Icc a b, M - (1 / 2 : ℝ) ^ n < f x := by
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have happrox : M - (1 / 2 : ℝ) ^ n < M := by
      have hpow_pos : 0 < (1 / 2 : ℝ) ^ n := by
        positivity
      linarith

    obtain ⟨y, hy, hyM⟩ :=
      exists_lt_of_lt_csSup hvalues_nonempty happrox
    change ∃ x ∈ Set.Icc a b, f x = y at hy
    rcases hy with ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    rw [hxy]
    exact hyM

  let u : ℕ → ℝ := fun n => Classical.choose (hselect n)

  have hu_mem (n : ℕ) : u n ∈ Set.Icc a b :=
    (Classical.choose_spec (hselect n)).1

  have hu_lower (n : ℕ) :
      M - (1 / 2 : ℝ) ^ n < f (u n) :=
    (Classical.choose_spec (hselect n)).2

  have hu_upper (n : ℕ) : f (u n) ≤ M :=
    hM_upper (u n) (hu_mem n)

  -- The function values remain within (1/2)^n of M.

  have hdist (n : ℕ) :
      dist (f (u n)) M ≤ (1 / 2 : ℝ) ^ n := by
    rw [Real.dist_eq, abs_le]
    constructor
    · have hlow := hu_lower n
      linarith
    · have hpos : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      have hupp := hu_upper n
      linarith

  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

  have hfseq : Tendsto (fun n : ℕ => f (u n)) atTop (𝓝 M) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hEventually :
        ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < ε := by
      filter_upwards [hpow.eventually (Iio_mem_nhds hε)] with n hn
      exact hn
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventually
    refine ⟨N, ?_⟩
    intro n hn
    exact lt_of_le_of_lt (hdist n) (hN n hn)

  -- Part C: Apply Bolzano–Weierstrass to the sequence of points u(n).
  -- The sequence is bounded because every u(n) belongs to [a,b].
  -- Thus, there is a strictly increasing index map φ such that
  -- u(φ(n)) converges to some L in [a,b].

  have hu_bounded : ∃ C : ℝ, ∀ n : ℕ, |u n| ≤ C := by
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

  obtain ⟨L, φ, hφ, hconv⟩ :=
    LeanPlayGround.BolzanoWeierstrass.bolzano_weierstrass u hu_bounded

  have hLmem : L ∈ Set.Icc a b := by
    exact isClosed_Icc.mem_of_tendsto hconv
      (Filter.Eventually.of_forall (fun n => hu_mem (φ n)))

  -- A subsequence of a convergent sequence has the same limit.
  -- Hence f(u(φ(n))) also converges to M.

  have hsubseqM :
      Tendsto (fun n : ℕ => f (u (φ n))) atTop (𝓝 M) := by
    exact hfseq.comp hφ.tendsto_atTop

  -- Part D: Use continuity to show that f(L) = M.
  -- Since u(φ(n)) converges to L within [a,b], continuity gives
  -- f(u(φ(n))) -> f(L). The same sequence also converges to M.
  -- By uniqueness of limits, f(L) = M, so L attains the maximum.

  have hfL : ContinuousWithinAt f (Set.Icc a b) L :=
    hf.continuousWithinAt hLmem

  have hconvWithin :
      Tendsto (fun n : ℕ => u (φ n))
        atTop (𝓝[Set.Icc a b] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun n : ℕ => u (φ n))
      hconv
      (Filter.Eventually.of_forall (fun n => hu_mem (φ n)))

  have hcont :
      Tendsto (fun n : ℕ => f (u (φ n))) atTop (𝓝 (f L)) :=
    hfL.tendsto.comp hconvWithin

  have hLM : f L = M := tendsto_nhds_unique hcont hsubseqM

  refine ⟨L, hLmem, ?_⟩
  intro x hx
  rw [hLM]
  exact hM_upper x hx

end LeanPlayGround.Weierstrass
