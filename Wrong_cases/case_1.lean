import Mathlib

open Filter
open scoped Topology

lemma limit_x :
    Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  exact tendsto_id.mono_left nhdsWithin_le_nhds

lemma limit_sin_inv :
    Tendsto (fun x : ℝ => Real.sin (1 / x))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  continuity

lemma limit_product :
    Tendsto (fun x : ℝ => x * Real.sin (1 / x))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have h1 := limit_x
  have h2 := limit_sin_inv
  convert h1.mul h2 using 1
  · ext x
    simp
  · simp
