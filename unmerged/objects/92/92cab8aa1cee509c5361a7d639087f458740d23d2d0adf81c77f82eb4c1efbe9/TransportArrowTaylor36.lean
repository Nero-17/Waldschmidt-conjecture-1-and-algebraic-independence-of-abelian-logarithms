import Q484.CrystalFull.TransportArrowComplete
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_taylor36 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) A W,
      ∃ j : TraceFrobRelated p (r*m) B W, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (tgt : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) C Z,
      ∃ j : TraceFrobRelated p (r*m) D Z, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-c) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-d))
    (sq : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∃ U,
      TransportArrowLevel p (r*m) A C W Z X n U ∧ TransportArrowLevel p (r*m) B D W Z Y n U) :
    (traceGauge c * X.map ι * traceGauge (-a)) * S⁻¹ =
      S⁻¹ * (traceGauge d * Y.map ι * traceGauge (-b)) := by
  have h := transport_arrow_complete hv ι X Y S S a b c d hs hs src tgt sq
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hs
  apply hs.mul_left_cancel
  rw [← mul_assoc, ← h, mul_assoc _ S S⁻¹, Matrix.mul_nonsing_inv _ hd, mul_one,
      ← mul_assoc S S⁻¹, Matrix.mul_nonsing_inv _ hd, one_mul]
#print axioms transport_arrow_taylor36
end Q484.Crystal

