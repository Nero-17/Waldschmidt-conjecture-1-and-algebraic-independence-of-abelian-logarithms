import Q484.FourierCut.GridPhysical

namespace Q484.Height
open Q484.FourierCut
variable {d : ℕ}

theorem taylorAxisProjection (M : Matrix (Fin d) (Fin d) ℂ) (p z : Fin d → ℂ)
    (L : (Fin d → ℂ) →ₗ[ℂ] ℂ) (c : Fin d → ℂ)
    (hc : ∀ i, L (symbolDirections M i) = c i) (t : ℂ) :
    HasDerivAt (fun a : ℂ => L (p + ∑ i, (a • z) i • symbolDirections M i))
      (∑ i, z i * c i) t := by
  have he (a : ℂ) :
      L (p + ∑ i, (a • z) i • symbolDirections M i) = L p + a * ∑ i, z i * c i := by
    simp only [map_add, map_sum, map_smul, hc, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  simp_rw [he]
  simpa using (((hasDerivAt_id' t).mul_const (∑ i, z i * c i)).const_add (L p))

theorem taylorAffineProjection (M : Matrix (Fin d) (Fin d) ℂ) (p z : Fin d → ℂ)
    (L : (Fin d → ℂ) →ₗ[ℂ] ℂ) (b : ℂ) (c : Fin d → ℂ)
    (hc : ∀ i, L (symbolDirections M i) = c i) (t : ℂ) :
    HasDerivAt (fun a : ℂ => b + L (p + ∑ i, (a • z) i • symbolDirections M i))
      (∑ i, z i * c i) t :=
  (taylorAxisProjection M p z L c hc t).const_add b

theorem taylorRawProjection (M : Matrix (Fin d) (Fin d) ℂ) (p z : Fin d → ℂ)
    (j : Fin d) (t : ℂ) :
    HasDerivAt (fun a : ℂ => (p + ∑ i, (a • z) i • symbolDirections M i) j)
      (∑ i, z i * (M i j / (2 * Real.pi * Complex.I))) t :=
  taylorAxisProjection M p z (LinearMap.proj j) (fun i => symbolDirections M i j)
    (fun _ => rfl) t

#print axioms taylorAxisProjection
#print axioms taylorAffineProjection
#print axioms taylorRawProjection
end Q484.Height
