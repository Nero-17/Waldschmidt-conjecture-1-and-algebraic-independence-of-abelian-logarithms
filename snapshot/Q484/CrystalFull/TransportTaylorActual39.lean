import Q484.CrystalFull.TransportStableGauge38
import Q484.CrystalFull.TransportTaylorPower38

namespace Q484.Crystal

theorem transportTaylorActual39 {R K : Type*} [CommRing R] [Field K]
    {p r m : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
    (w : TraceFrobRelated p r W W) (S : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (hl : IsUnit ((l.matrix hv).map ι)) (hs : IsUnit S)
    (ht : IsUnit ((w.matrix hv).map ι))
    (h : (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ =
      (j.matrix hv).map ι * traceGauge (-b)) :
    let T := (w.matrix hv).map ι
    let P₀ := (T⁻¹)^m * ((l.matrix hv).map ι * traceGauge (-a))
    let P := (T⁻¹)^m * ((j.matrix hv).map ι * traceGauge (-b))
    (P₀⁻¹ * T * P₀) * S⁻¹ = S⁻¹ * (P⁻¹ * T * P) := by
  obtain ⟨h₀,hp,e⟩ := transportStableGauge38 hv ι l j w S a b hl hs h
  dsimp only
  rw [transportTaylorPower38 _ _ ht h₀ m, transportTaylorPower38 _ _ ht hp m]
  exact e

#print axioms transportTaylorActual39
end Q484.Crystal
