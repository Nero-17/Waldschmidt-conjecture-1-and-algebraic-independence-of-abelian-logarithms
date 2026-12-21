import Q484.CrystalFull.TransportArrowSelected20
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_selected_event23 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (event : ∀ᶠ m : ℕ in atTop, ∃ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
    (k : TraceFrobRelated p (r*m) C Z) (t : TraceFrobRelated p (r*m) D Z),
    (IsUnit ((l.matrix hv).map ι)) ∧ (IsUnit ((k.matrix hv).map ι)) ∧
    ((l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b)) ∧
    ((k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d)) ∧
    ∀ n : ℕ, let π := Ideal.Quotient.mk (J^(n+1))
      let g := traceTransportPadicPD p (R ⧸ J^(n+1))
      ∀ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^(r*m)))
        (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^(r*m)))
        (U : TraceFrobAction g (p^(n+1)) (C.map π) (Z.map π) (p^(r*m)))
        (V : TraceFrobAction g (p^(n+1)) (D.map π) (Z.map π) (p^(r*m))), ∃ (M : Matrix (Fin 2) (Fin 2) (R ⧸ J^(n+1))),
      U.matrix * X.map π = M * P.matrix ∧ V.matrix * Y.map π = M * Q.matrix) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by

  obtain ⟨m,l,j,k,t,hl,hk,el,ek,sq⟩ := event.exists
  apply transport_arrow_selected20 hv ι X Y S T a b c d hs ht l j k t hl hk el ek
  intro n π g
  obtain ⟨P⟩ := trace_transport_matrix_reduction A W hv (r*m) l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2 n
  obtain ⟨Q⟩ := trace_transport_matrix_reduction B W hv (r*m) j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 n
  obtain ⟨U⟩ := trace_transport_matrix_reduction C Z hv (r*m) k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 n
  obtain ⟨V⟩ := trace_transport_matrix_reduction D Z hv (r*m) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 n
  exact ⟨P,Q,U,V,sq n P Q U V⟩
#print axioms transport_arrow_selected_event23
end Q484.Crystal
