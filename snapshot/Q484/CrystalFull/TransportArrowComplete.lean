import Q484.CrystalFull.TransportArrowDiagram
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

def TransportArrowLevel (p r : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R]
    (A C W Z : WeierstrassCurve.Affine R)
    [A.IsElliptic] [C.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    (X : Matrix (Fin 2) (Fin 2) R) (n : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p:R)})^(n+1))) : Prop :=
  let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
  ∀ (P : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1)))
      (p^(n+1)) (C.map π) (Z.map π) (p^r))
    (Q : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1)))
      (p^(n+1)) (A.map π) (W.map π) (p^r)),
    TransportArrowDiagram P Q (X.map π) Y

theorem transport_arrow_level (a : TraceFrobRelated p r A W) (c : TraceFrobRelated p r C Z)
    (hv : ¬ IsUnit (p:R)) (X : Matrix (Fin 2) (Fin 2) R) (n : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (R ⧸ J^(n+1)))
    (sq : TransportArrowLevel p r A C W Z X n Y) :
    let π := Ideal.Quotient.mk (J^(n+1))
    (c.matrix hv).map π * X.map π = Y * (a.matrix hv).map π := by
  intro π
  obtain ⟨P⟩ := trace_transport_matrix_reduction C Z hv r c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 n
  obtain ⟨Q⟩ := trace_transport_matrix_reduction A W hv r a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 n
  unfold π TraceFrobRelated.matrix
  rw [trace_complete_frob_reduce C Z hv r c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 n _ P,
    trace_complete_frob_reduce A W hv r a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 n _ Q]
  exact (sq P Q).square

theorem transport_arrow_complete (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) A W,
      ∃ j : TraceFrobRelated p (r*m) B W, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (tgt : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) C Z,
      ∃ j : TraceFrobRelated p (r*m) D Z, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (j.matrix hv).map ι * traceGauge (-d))
    (sq : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∃ U,
      TransportArrowLevel p (r*m) A C W Z X n U ∧ TransportArrowLevel p (r*m) B D W Z Y n U) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  obtain ⟨m,⟨l,j,hl,el⟩,⟨k,t,hk,ek⟩,hm⟩ := (src.and (tgt.and sq)).exists
  apply transport_arrow_short _ _ _ _ _ _ _ _ _ _ _ _ hl hk hs ht el ek
  apply transport_arrow_separated (p:=p) ι _ _ _ _ X Y hl
  intro n
  obtain ⟨U,hx,hy⟩ := hm n
  exact ⟨U,transport_arrow_level l k hv X n U hx, transport_arrow_level j t hv Y n U hy⟩

#print axioms transport_arrow_complete
end Q484.Crystal
