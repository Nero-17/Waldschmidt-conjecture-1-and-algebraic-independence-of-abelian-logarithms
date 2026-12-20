import Q484.CrystalFull.TransportArrowFunctor
import Q484.CrystalFull.TransportArrowNatural
import Q484.Crystal.TraceTransportRelated
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_crys (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) A W,
      ∃ j : TraceFrobRelated p (r*m) B W, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (tgt : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) C Z,
      ∃ j : TraceFrobRelated p (r*m) D Z, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (j.matrix hv).map ι * traceGauge (-d))
    (sq : ∀ᶠ m : ℕ in atTop,
      ∀ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
        (k : TraceFrobRelated p (r*m) C Z) (t : TraceFrobRelated p (r*m) D Z) (n : ℕ),
      let π := Ideal.Quotient.mk (J^(n+1))
      TransportArrowCrys ((l.matrix hv).map π) ((j.matrix hv).map π)
        ((k.matrix hv).map π) ((t.matrix hv).map π) (X.map π) (Y.map π)) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  obtain ⟨m,⟨l,j,hl,el⟩,⟨k,t,hk,ek⟩,hm⟩ := (src.and (tgt.and sq)).exists
  apply transport_arrow_short _ _ _ _ _ _ _ _ _ _ _ _ hl hk hs ht el ek
  apply transport_arrow_separated (p:=p) ι _ _ _ _ X Y hl
  exact fun n => (hm l j k t n).square
#print axioms transport_arrow_crys
end Q484.Crystal
