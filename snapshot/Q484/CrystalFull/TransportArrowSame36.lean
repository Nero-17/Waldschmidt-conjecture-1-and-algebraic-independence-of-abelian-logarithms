import Q484.CrystalFull.TransportArrowTaylor36
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B W : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
set_option maxHeartbeats 2900000

theorem transport_arrow_same36 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S : Matrix (Fin 2) (Fin 2) K)
    (a b : K) (hs : IsUnit S)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) A W,
      ∃ j : TraceFrobRelated p (r*m) B W, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (sq : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∃ U,
      TransportArrowLevel p (r*m) A A W W X n U ∧ TransportArrowLevel p (r*m) B B W W Y n U) :
    (traceGauge a * X.map ι * traceGauge (-a)) * S⁻¹ =
      S⁻¹ * (traceGauge b * Y.map ι * traceGauge (-b)) :=
  transport_arrow_taylor36 hv ι X Y S a b a b hs src src sq

#print axioms transport_arrow_same36
end Q484.Crystal
