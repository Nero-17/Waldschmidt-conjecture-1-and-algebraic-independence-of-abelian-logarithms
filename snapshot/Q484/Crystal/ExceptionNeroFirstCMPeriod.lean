import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMPeriod (Ω C D : Matrix (Fin 2) (Fin 2) ℂ) (δ : ℂ)
    (hΩ : Ω.det = δ) (hd : δ ≠ 0) (h : D * Ω = Ω * C) :
    C * (δ • Ω⁻¹) = (δ • Ω⁻¹) * D ∧ (δ • Ω⁻¹).det = δ := by
  have hu : IsUnit Ω.det := isUnit_iff_ne_zero.mpr (hΩ.trans_ne hd)
  constructor
  · have e := congrArg (fun M => Ω⁻¹ * M * Ω⁻¹) h
    change Ω⁻¹ * (D * Ω) * Ω⁻¹ = Ω⁻¹ * (Ω * C) * Ω⁻¹ at e
    rw [← Matrix.mul_assoc Ω⁻¹ Ω C, Matrix.nonsing_inv_mul Ω hu, one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc D, Matrix.mul_nonsing_inv Ω hu, mul_one] at e
    rw [mul_smul_comm, smul_mul_assoc, e]
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, hΩ]
    field_simp
    rw [Ring.inverse_eq_inv, mul_inv_cancel₀ hd]

#print axioms firstCMPeriod
end Q484.Crystal.NeroFirstCopy
