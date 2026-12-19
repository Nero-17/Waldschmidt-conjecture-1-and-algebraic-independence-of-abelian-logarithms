import Q484.CrystalFull.TransportArrowJointBasis28
namespace Q484.Crystal
open Q484.CrystalFull
variable {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B W : WeierstrassCurve R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5000000

theorem transportArrowJointFinite29 (hv : ¬ IsUnit (p:R))
    (l : TraceFrobRelated p r A W) (j : TraceFrobRelated p r B W) (n : ℕ) :
    let π := Ideal.Quotient.mk (J^(n+1))
    let g := traceTransportPadicPD p (R ⧸ J^(n+1))
    ∃ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^r))
      (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^r)),
      ∀ z : (R ⧸ J^(n+1)) × (R ⧸ J^(n+1)),
        transportArrowJointData28 P Q
          (z.1 * π (l.matrix hv 0 0) + z.2 * π (l.matrix hv 1 0),
           z.1 * π (l.matrix hv 0 1) + z.2 * π (l.matrix hv 1 1))
          (z.1 * π (j.matrix hv 0 0) + z.2 * π (j.matrix hv 1 0),
           z.1 * π (j.matrix hv 0 1) + z.2 * π (j.matrix hv 1 1)) := by
  intro π g
  obtain ⟨P,hP⟩ := crystalFrobFinite l hv n
  obtain ⟨Q,hQ⟩ := crystalFrobFinite j hv n
  refine ⟨P,Q,?_⟩
  intro z
  obtain ⟨s,hs⟩ := hP P.start P.stop z
  obtain ⟨t,ht⟩ := hQ Q.start Q.stop z
  exact transportArrowJointBasis28 P Q _ _ z s t hs ht

#print axioms transportArrowJointFinite29
end Q484.Crystal
