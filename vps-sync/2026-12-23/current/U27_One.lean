import Mathlib

namespace Q484.Height
open Filter

/-- In the index-one branch, reduction of the saturated lattice is onto.
The induced map from the lattice quotient bounds the recomputed index.
Hadamard is supplied in row-length form for the same basis. -/
theorem u27One {Q R : Type*} [Fintype Q] [Fintype R]
    (e : ℕ) (he : e ≤ 9) (B : ℝ) (hB : 0 < B)
    (d : ℕ) (hd : d = 1) (reduce : Q → R)
    (onto : d = 1 → Function.Surjective reduce)
    (row : Fin e → Fin 9 → ℝ) (bound : ∀ i j, |row i j| ≤ B)
    (hadamard : (Fintype.card Q : ℝ) ≤
      ∏ i, Real.sqrt (∑ j, row i j ^ 2)) :
    Fintype.card R ≤ Fintype.card Q ∧
    (Fintype.card Q : ℝ) ≤ (3 : ℝ)^e * B^e ∧
    (Fintype.card R : ℝ) / B^e ≤ (3 : ℝ)^9 := by
  have red := Fintype.card_le_of_surjective reduce (onto hd)
  have rows (i : Fin e) : Real.sqrt (∑ j, row i j ^ 2) ≤ 3 * B := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _j : Fin 9, B ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound i j) 2
      _ = (3 * B) ^ 2 := by simp; ring
  have h : (Fintype.card Q : ℝ) ≤ (3 : ℝ)^e * B^e := by
    refine hadamard.trans ?_
    calc
      _ ≤ ∏ _i : Fin e, 3 * B :=
        Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) (fun i _ => rows i)
      _ = _ := by simp [mul_pow]
  refine ⟨red, h, (div_le_iff₀ (pow_pos hB e)).mpr ?_⟩
  have red' : (Fintype.card R : ℝ) ≤ Fintype.card Q := by exact_mod_cast red
  exact red'.trans (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) he) (by positivity)))

theorem u27OneNoMargin (r : ℕ → ℝ)
    (bound : ∀ᶠ n in atTop, r n ≤ (3 : ℝ)^9) :
    ¬ Tendsto r atTop atTop := by
  intro h
  obtain ⟨n, hn, hn'⟩ := (bound.and (h.eventually (eventually_gt_atTop ((3 : ℝ)^9)))).exists
  exact (not_lt_of_ge hn) hn'

end Q484.Height
