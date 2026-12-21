import JPackSevenCut

namespace Q484.PackSeven
noncomputable section

def nearestDyadic (M : ℕ) (x : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ M * x + 1 / 2⌋ : ℝ) / (2 : ℝ) ^ M

theorem nearestDyadic_error (M : ℕ) (x : ℝ) :
    |x - nearestDyadic M x| ≤ 1 / (2 * (2 : ℝ) ^ M) := by
  have hp : 0 < (2 : ℝ) ^ M := by positivity
  have hlo := Int.floor_le ((2 : ℝ) ^ M * x + 1 / 2)
  have hhi := Int.lt_floor_add_one ((2 : ℝ) ^ M * x + 1 / 2)
  unfold nearestDyadic
  generalize ⌊(2 : ℝ) ^ M * x + 1 / 2⌋ = a at hlo hhi ⊢
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

def gaussian (M : ℕ) (z : ℂ) : ℂ :=
  (nearestDyadic M z.re : ℂ) + (nearestDyadic M z.im : ℂ) * Complex.I

theorem gaussian_grid (M : ℕ) (z : ℂ) :
    ∃ a b : ℤ, gaussian M z =
      ((a : ℂ) / (2 : ℂ) ^ M) + ((b : ℂ) / (2 : ℂ) ^ M) * Complex.I := by
  refine ⟨⌊(2 : ℝ) ^ M * z.re + 1 / 2⌋, ⌊(2 : ℝ) ^ M * z.im + 1 / 2⌋, ?_⟩
  simp [gaussian, nearestDyadic]

theorem gaussian_error (M : ℕ) (z : ℂ) : ‖z - gaussian M z‖ ≤ 1 / (2 : ℝ)^M := by
  have he : z - gaussian M z =
      ((z.re - nearestDyadic M z.re : ℝ) : ℂ) +
      ((z.im - nearestDyadic M z.im : ℝ) : ℂ) * Complex.I := by
    unfold gaussian
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    calc
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) -
          ((nearestDyadic M z.re : ℂ) +
           (nearestDyadic M z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im]
      _ = _ := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add (nearestDyadic_error M z.re) (nearestDyadic_error M z.im)).trans ?_
  exact le_of_eq (by field_simp <;> ring)

theorem gaussian_jet {ι : Type*} [Fintype ι] (M : ℕ) (c w : ι → ℂ)
    (B : ℝ) (hw : ∀ i, ‖w i‖ ≤ B) :
    ‖(∑ i, c i * w i) - (∑ i, gaussian M (c i) * w i)‖ ≤
      (Fintype.card ι : ℝ) * (1 / (2 : ℝ) ^ M) * B :=
  rounded_jet c (fun i => gaussian M (c i)) w _ B (fun i => gaussian_error M (c i)) hw

end
end Q484.PackSeven

