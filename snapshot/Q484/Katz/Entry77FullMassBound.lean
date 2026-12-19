import Q484.Smooth.SimplexMass
namespace Q484.Katz
open Q484.Smooth MvPolynomial
variable {V W U F : Type} [Field F]

theorem entry77FullMassScale (p : MvPolynomial V F) (ψ : F →+* ℂ) (b : ℕ) :
    simplexMass (MvPolynomial.map ψ (C (b:F) * p)) = (b:ℝ) * simplexMass (MvPolynomial.map ψ p) := by
  rw [map_mul,map_C,map_natCast]
  apply le_antisymm
  · refine (simplexMass_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (simplexMass_nonneg _))
    simpa only [Complex.norm_natCast] using (simplexMass_C (ι:=V) (b:ℂ))
  · refine le_trans ?_ (simplexMass_partial _ (MvPolynomial.map ψ p).support)
    unfold simplexMass
    rw [Finset.mul_sum]
    simp only [coeff_C_mul,norm_mul,Complex.norm_natCast,le_refl]

theorem entry77FullMassBound (q : MvPolynomial V F) (poly : MvPolynomial W F)
    (ψ : F →+* ℂ) {b₀ den : ℕ} {cost : ℝ} (hb : 0 < b₀) (hd : 0 < den)
    (hm : simplexMass (MvPolynomial.map ψ (C ((b₀*den:ℕ):F) * poly)) ≤
      simplexMass (MvPolynomial.map ψ (C (b₀:F) * q)) * Real.exp (2*cost)) :
    simplexMass (MvPolynomial.map ψ poly) ≤ simplexMass (MvPolynomial.map ψ q) * Real.exp (2*cost) := by
  rw [entry77FullMassScale,entry77FullMassScale,mul_assoc] at hm
  apply le_of_mul_le_mul_left _ (show 0 < (b₀:ℝ) by exact_mod_cast hb)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_right b₀ hd))
    (simplexMass_nonneg _)).trans hm

theorem entry77FullMassUniform (q : U → MvPolynomial V F) (poly : U → MvPolynomial W F)
    (den : U → ℕ) (cost : U → ℝ) {b₀ : ℕ} {H C₀ : ℝ}
    (hb : 0 < b₀) (hd : ∀ u, 0 < den u)
    (hm : ∀ u (ψ : F →+* ℂ), simplexMass (MvPolynomial.map ψ (C ((b₀*den u:ℕ):F) * poly u)) ≤
      simplexMass (MvPolynomial.map ψ (C (b₀:F) * q u)) * Real.exp (2*cost u))
    (hq : ∀ (ψ : F →+* ℂ) u, simplexMass (MvPolynomial.map ψ (q u)) ≤ H)
    (hc : ∀ u, cost u ≤ C₀) :
    ∀ (ψ : F →+* ℂ) u, simplexMass (MvPolynomial.map ψ (poly u)) ≤ H * Real.exp (2*C₀) := by
  intro ψ u
  refine (entry77FullMassBound _ _ ψ hb (hd u) (hm u ψ)).trans ?_
  exact mul_le_mul (hq ψ u) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc u) (by norm_num)))
    (Real.exp_pos _).le ((simplexMass_nonneg _).trans (hq ψ u))
#print axioms entry77FullMassBound
#print axioms entry77FullMassUniform
end Q484.Katz
