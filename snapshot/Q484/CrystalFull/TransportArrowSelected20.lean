import Q484.CrystalFull.TransportArrowComplete
import Q484.CrystalFull.TransportArrowNatural
import Q484.CrystalFull.TransportSourceSquare
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_selected20 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (l : TraceFrobRelated p r A W) (j : TraceFrobRelated p r B W)
    (k : TraceFrobRelated p r C Z) (t : TraceFrobRelated p r D Z)
    (hl : IsUnit ((l.matrix hv).map ι)) (hk : IsUnit ((k.matrix hv).map ι))
    (el : (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (ek : (k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d))
    (sq : ∀ n : ℕ, let π := Ideal.Quotient.mk (J^(n+1))
      let g := traceTransportPadicPD p (R ⧸ J^(n+1))
      ∃ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^r))
        (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^r))
        (U : TraceFrobAction g (p^(n+1)) (C.map π) (Z.map π) (p^r))
        (V : TraceFrobAction g (p^(n+1)) (D.map π) (Z.map π) (p^r))
        (M : Matrix (Fin 2) (Fin 2) (R ⧸ J^(n+1))),
      U.matrix * X.map π = M * P.matrix ∧ V.matrix * Y.map π = M * Q.matrix) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  apply transport_arrow_short _ _ _ _ _ _ _ _ _ _ _ _ hl hk hs ht el ek
  apply transport_arrow_separated (p:=p) ι _ _ _ _ X Y hl
  intro n π
  obtain ⟨P,Q,U,V,M,h⟩ := sq n
  refine ⟨M,?_⟩
  unfold π TraceFrobRelated.matrix
  rw [trace_complete_frob_reduce A W hv r l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2 n _ P,
    trace_complete_frob_reduce B W hv r j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 n _ Q,
    trace_complete_frob_reduce C Z hv r k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 n _ U,
    trace_complete_frob_reduce D Z hv r t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 n _ V]
  exact h
#print axioms transport_arrow_selected20
end Q484.Crystal
