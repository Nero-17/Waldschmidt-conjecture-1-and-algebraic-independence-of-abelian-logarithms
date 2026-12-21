import Q484.CrystalFull.JetSectionEval
namespace Q484.CrystalFull
open PowerSeries
variable {K R : Type*} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [CommRing R]

theorem descendThreeBoundN6 (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1) (u : K) (hu : ‖u‖ < 1)
    (e : PowerSeries R →+* K)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (coeff n s) * u^n) (e s))
    (a₁ a₃ b₂ x y d : PowerSeries R) (j : Fin 3) :
    ‖(![e x + e b₂ / 12, 2 * e y + e a₁ * e x + e a₃, e d + e a₁ / 2] : Fin 3 → K) j‖ ≤
      ‖(12 : K)⁻¹‖ := by
  rw [← jetLong_specialize e a₁ a₃ b₂ x y d]
  simp only [div_eq_mul_inv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (jetSection_eval_bound i hi u hu e es _)

#print axioms descendThreeBoundN6
end Q484.CrystalFull
