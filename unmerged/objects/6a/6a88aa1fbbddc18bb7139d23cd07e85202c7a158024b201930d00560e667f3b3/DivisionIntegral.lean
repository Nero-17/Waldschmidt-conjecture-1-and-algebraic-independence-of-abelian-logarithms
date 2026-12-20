import Mathlib

namespace Q484.Height
open Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

/-- A single leading coefficient clears every root; passing to integral
coefficients does not require the coefficients to be rational integers. -/
theorem integral_leading_root (P : K[X]) (a : K)
    (hp : ∀ i, IsIntegral ℤ (P.coeff i)) (ha : P.eval a = 0) :
    IsIntegral ℤ (P.leadingCoeff*a) := by
  let f := algebraMap (integralClosure ℤ K) K
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have h : P ∈ (mapRingHom f).range := (mem_map_range f).mpr
    (fun i => ⟨⟨_,hp i⟩,rfl⟩)
  obtain ⟨Q,hQ⟩ := h
  change Q.map f = P at hQ
  rw [← hQ,leadingCoeff_map_of_injective hf]
  have e : aeval a Q = 0 := by
    rw [aeval_def,← eval_map]
    exact hQ ▸ ha
  have H := isIntegral_leadingCoeff_smul Q a e
  rw [Algebra.smul_def] at H
  exact isIntegral_trans (R := ℤ) _ H

theorem division_monic_integral (P : K[X]) (a : K) (d : ℕ)
    (monic : P.Monic) (clear : ∀ i, IsIntegral ℤ ((d:K)*P.coeff i))
    (root : P.eval a = 0) : IsIntegral ℤ ((d:K)*a) := by
  have h := integral_leading_root (C (d:K)*P) a
    (fun i => by rw [coeff_C_mul]; exact clear i) (by simp [root])
  simpa only [leadingCoeff_mul,leadingCoeff_C,monic.leadingCoeff,mul_one] using h

theorem division_phi_integral (Φ Ψ : K[X]) (x a : K) (d : ℕ)
    (hx : IsIntegral ℤ ((d:K)*x))
    (hΦ : ∀ i, IsIntegral ℤ (Φ.coeff i)) (hΨ : ∀ i, IsIntegral ℤ (Ψ.coeff i))
    (monic : (Φ-C x*Ψ).Monic) (root : Φ.eval a = x * Ψ.eval a) :
    IsIntegral ℤ ((d:K)*a) := by
  apply division_monic_integral _ _ d monic
  · intro i
    rw [coeff_sub,coeff_C_mul,mul_sub,← mul_assoc (d:K) x]
    exact ((isIntegral_natCast d).mul (hΦ i)).sub (hx.mul (hΨ i))
  · simp [root]

end
end Q484.Height

