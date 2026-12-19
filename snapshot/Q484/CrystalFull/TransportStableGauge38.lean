import Q484.CrystalFull.TransportTaylorReference37

namespace Q484.Crystal

theorem transportStableGauge38 {R K : Type*} [CommRing R] [Field K]
    {p r m : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
    (w : TraceFrobRelated p r W W) (S : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (hl : IsUnit ((l.matrix hv).map ι)) (hs : IsUnit S)
    (h : (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ =
      (j.matrix hv).map ι * traceGauge (-b)) :
    let P₀ := (l.matrix hv).map ι * traceGauge (-a)
    let P := (j.matrix hv).map ι * traceGauge (-b)
    let T := (w.matrix hv).map ι
    IsUnit P₀ ∧ IsUnit P ∧ (P₀⁻¹ * T * P₀) * S⁻¹ = S⁻¹ * (P⁻¹ * T * P) := by
  intro P₀ P T
  have hg : IsUnit (traceGauge (-a)) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [trace_gauge_det]; exact isUnit_one)
  have h₀ : IsUnit P₀ := hl.mul hg
  have hi : IsUnit S⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        exact ((Matrix.isUnit_iff_isUnit_det _).mp hs).inv)
  have he : P₀ * S⁻¹ = P := h
  have hp : IsUnit P := he ▸ h₀.mul hi
  exact ⟨h₀, hp, transportTaylorReference37 P₀ P T S h₀ hp he⟩

#print axioms transportStableGauge38
end Q484.Crystal
