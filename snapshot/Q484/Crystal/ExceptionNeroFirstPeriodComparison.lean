import Q484.Crystal.ExceptionNeroFirstNonzero
namespace Q484.Crystal.NeroFirstCopy

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstPeriodComparison {I F : Type} [Field F] (σ : F →+* ℂ)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : I → M₂) (Ω' : I × Fin 4 → M₂)
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ) (ha : ∀ l, (A l).det = 1)
    (hb : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map σ * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ)) :
    (∀ i, (δ • (Ω i)⁻¹).det = δ) ∧
    (∀ l, (Ω' l).det = δ) ∧
    (∀ l, (δ • (Ω' l)⁻¹).det = δ) ∧
    (∀ l, (δ • (Ω' l)⁻¹) * (A l).map σ = (B l).map (Rat.castHom ℂ) * (δ • (Ω l.1)⁻¹)) := by
  have unit (M : M₂) (hm : M.det = δ) : (δ • M⁻¹).det = δ := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, hm, sq, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  have det (l) : (Ω' l).det = δ := by
    have h := congrArg Matrix.det (period l)
    have al : ((A l).map σ).det = 1 :=
      (σ.map_det (A l)).symm.trans ((congrArg σ (ha l)).trans (map_one _))
    have bl : ((B l).map (Rat.castHom ℂ)).det = 1 :=
      ((Rat.castHom ℂ).map_det (B l)).symm.trans
        ((congrArg (Rat.castHom ℂ) (hb l)).trans (map_one _))
    rw [Matrix.det_mul, Matrix.det_mul, al, bl, hΩ, one_mul, mul_one] at h
    exact h.symm
  refine ⟨fun i => unit _ (hΩ i), det, fun l => unit _ (det l), fun l => ?_⟩
  have h := congrArg (fun M => (Ω' l)⁻¹ * M * (Ω l.1)⁻¹) (period l)
  have hu : IsUnit (Ω l.1).det := by rw [hΩ]; exact isUnit_iff_ne_zero.mpr hd
  have hv : IsUnit (Ω' l).det := by rw [det]; exact isUnit_iff_ne_zero.mpr hd
  rw [← Matrix.mul_assoc, Matrix.mul_assoc ((Ω' l)⁻¹ * (A l).map σ),
    Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hv, Matrix.one_mul] at h
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

#print axioms firstPeriodComparison
end Q484.Crystal.NeroFirstCopy
