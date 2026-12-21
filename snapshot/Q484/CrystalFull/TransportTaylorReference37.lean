import Q484.CrystalFull.TransportArrowComplete

namespace Q484.Crystal
open Matrix Filter

theorem transportTaylorReference37 {K : Type*} [Field K]
    (P₀ P T S : Matrix (Fin 2) (Fin 2) K)
    (h₀ : IsUnit P₀) (hp : IsUnit P) (h : P₀ * S⁻¹ = P) :
    (P₀⁻¹ * T * P₀) * S⁻¹ = S⁻¹ * (P⁻¹ * T * P) := by
  have d₀ := (Matrix.isUnit_iff_isUnit_det _).mp h₀
  have d := (Matrix.isUnit_iff_isUnit_det _).mp hp
  apply h₀.mul_left_cancel
  calc
    P₀ * (P₀⁻¹ * T * P₀ * S⁻¹) = T * P := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ d₀,
        one_mul, mul_assoc, h]
    _ = P₀ * (S⁻¹ * (P⁻¹ * T * P)) := by
      rw [← mul_assoc, h, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ d, one_mul]

theorem transportTaylorStable37 {R K : Type*} [CommRing R] [Field K]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (S : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (C F : Matrix (Fin 2) (Fin 2) K)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) A W,
      ∃ j : TraceFrobRelated p (r*m) B W,
      let P₀ := (l.matrix hv).map ι * traceGauge (-a)
      let P := (j.matrix hv).map ι * traceGauge (-b)
      IsUnit P₀ ∧ IsUnit P ∧ P₀ * S⁻¹ = P ∧
      ∃ T : Matrix (Fin 2) (Fin 2) K, C = P₀⁻¹ * T * P₀ ∧ F = P⁻¹ * T * P) :
    C * S⁻¹ = S⁻¹ * F := by
  obtain ⟨m,l,j,h₀,hp,h,T,hC,hF⟩ := src.exists
  rw [hC,hF]
  exact transportTaylorReference37 _ _ _ _ h₀ hp h

#print axioms transportTaylorReference37
#print axioms transportTaylorStable37
end Q484.Crystal
