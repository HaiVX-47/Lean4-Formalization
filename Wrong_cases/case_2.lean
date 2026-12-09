import Mathlib


open Complex


lemma sqrt_mul_rule (a b : ℂ) :
    Complex.sqrt a * Complex.sqrt b = Complex.sqrt (a * b) := by
  rw [← Complex.sqrt_mul]

lemma sqrt_neg_one_product :
    Complex.sqrt (-1) * Complex.sqrt (-1) =
    Complex.sqrt ((-1) * (-1)) := by
  exact sqrt_mul_rule (-1) (-1)

lemma sqrt_product_eq_one :
    Complex.sqrt ((-1) * (-1)) = 1 := by
  norm_num

theorem wrong_conclusion :
    Complex.sqrt (-1) * Complex.sqrt (-1) = 1 := by
  calc
    Complex.sqrt (-1) * Complex.sqrt (-1)
        = Complex.sqrt ((-1) * (-1)) := sqrt_neg_one_product
    _ = 1 := sqrt_product_eq_one
