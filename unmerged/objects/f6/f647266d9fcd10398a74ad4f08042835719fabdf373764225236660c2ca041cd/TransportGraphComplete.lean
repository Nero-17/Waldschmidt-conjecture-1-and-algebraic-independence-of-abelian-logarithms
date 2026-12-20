import Q484.CrystalFull.TransportShortEventual
namespace Q484.Crystal
variable {R : Type*} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 3800000

def TransportFiniteGraph (p r : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R]
    (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    (X Y : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∀ n N : ℕ, ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) N
      (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))
      (W.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r),
    P.matrix * X.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))) =
      Y.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))) * P.matrix

theorem transport_graph_complete (h : TraceFrobRelated p r A W) (hu : ¬ IsUnit (p:R))
    {X Y : Matrix (Fin 2) (Fin 2) R} (sq : TransportFiniteGraph p r A W X Y) :
    h.matrix hu * X = Y * h.matrix hu := by
  funext i
  apply IsHausdorff.funext' J
  intro n j
  cases n with
  | zero => exact Ideal.Quotient.eq.mpr (by simp)
  | succ n =>
    obtain ⟨P⟩ := trace_transport_matrix_reduction A W hu r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n
    have e : (h.matrix hu * X).map (Ideal.Quotient.mk (J^(n+1))) =
        (Y * h.matrix hu).map (Ideal.Quotient.mk (J^(n+1))) := by
      rw [Matrix.map_mul,Matrix.map_mul,TraceFrobRelated.matrix,
        trace_complete_frob_reduce A W hu r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n _ P]
      exact sq n _ P
    exact congrFun (congrFun e i) j
#print axioms transport_graph_complete
end Q484.Crystal
