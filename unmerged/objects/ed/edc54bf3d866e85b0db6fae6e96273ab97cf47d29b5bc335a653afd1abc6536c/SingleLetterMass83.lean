import Q484.HeightFull.ChosenTowerCut

namespace Q484.CompareFull.Split
open Q484.Scales Q484.Smooth MvPolynomial Filter

/-- The dyadic charge is nonnegative, so the coefficient budget of the tower
rows also pays for the full support at the common stage precision. -/
theorem singleLetterMass83 {ρ : Type} [Fintype ρ] (b a₀ : ℕ) (ha : b+8 ≤ a₀) :
    ∀ᶠ m : ℕ in atTop, ∀ P₀ : ℝ, (m:ℝ) ≤ P₀ →
      ∀ {F S : Type} [Field F] [CharZero F] (letter : S → MvPolynomial ρ F)
        (D bits : ℕ) (G : ℝ),
        (∀ u, (letter u).totalDegree ≤ D) →
        (∀ (ψ : F →+* ℂ) u j, ‖ψ ((letter u).coeff j)‖ ≤ Real.exp G) →
        (D:ℝ) ≤ (m:ℝ)*(smoothR m)^(b+7) →
        G + (bits:ℝ)*Real.log 2 ≤ (m:ℝ)*(smoothR m)^(b+7) →
        ∀ (σ : F →ₐ[ℚ] ℂ) u, ((letter u).totalDegree:ℝ) ≤ P₀*(smoothR m)^a₀ ∧
          simplexMass (MvPolynomial.map σ.toRingHom (letter u)) ≤
            Real.exp (P₀*(smoothR m)^a₀) := by
  filter_upwards [chosenTowerCut (ρ := ρ) (fun _ : Unit => (0 : ℚ)) b a₀ ha 1] with m cut
  intro P₀ hp F S _ _ letter D bits G hdeg hcoeff hd hg
  have hcost : G ≤ (m:ℝ)*(smoothR m)^(b+7) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg bits)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans hg
  exact (cut P₀ hp letter D G hd hcost hdeg hcoeff le_rfl).2.2

#print axioms singleLetterMass83
end Q484.CompareFull.Split
