import Q484.CrystalFull.TransportPowerKillFinite
import Q484.CrystalFull.TransportSourceSeparated
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2000000

theorem transport_source_square (a : TraceFrobRelated p r A W) (hu : ¬ IsUnit (p:R))
    (X : Matrix (Fin 2) (Fin 2) R) (n : ℕ)
    (Z : Matrix (Fin 2) (Fin 2) (R ⧸ J^(n+1)))
    (sq : ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1))
        (A.map (Ideal.Quotient.mk (J^(n+1)))) (W.map (Ideal.Quotient.mk (J^(n+1)))) (p^r),
        TransportLiftDiagram P (X.map (Ideal.Quotient.mk (J^(n+1)))) Z) :
    (a.matrix hu).map (Ideal.Quotient.mk (J^(n+1))) * X.map (Ideal.Quotient.mk (J^(n+1))) =
      Z * (a.matrix hu).map (Ideal.Quotient.mk (J^(n+1))) := by
  obtain ⟨P⟩ := trace_transport_matrix_reduction A W hu r a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 n
  rw [TraceFrobRelated.matrix,
    trace_complete_frob_reduce A W hu r a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 n _ P]
  exact (sq P).square
#print axioms transport_source_square
end Q484.Crystal
