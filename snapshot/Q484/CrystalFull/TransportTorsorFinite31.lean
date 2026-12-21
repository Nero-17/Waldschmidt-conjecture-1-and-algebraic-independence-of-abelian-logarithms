import Q484.CrystalFull.TransportArrowJointFinite29
namespace Q484.Crystal
open Q484.CrystalFull
variable {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B W : WeierstrassCurve R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5000000

theorem transportTorsorFinite31 (hv : ¬ IsUnit (p:R))
    (l : TraceFrobRelated p r A W) (j : TraceFrobRelated p r B W) (n : ℕ) :
    let π := Ideal.Quotient.mk (J^(n+1))
    let g := traceTransportPadicPD p (R ⧸ J^(n+1))
    ∃ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^r))
      (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^r)),
      ∀ z : R × R,
        transportArrowJointData28 P Q
          (π (z.1 * l.matrix hv 0 0 + z.2 * l.matrix hv 1 0),
           π (z.1 * l.matrix hv 0 1 + z.2 * l.matrix hv 1 1))
          (π (z.1 * j.matrix hv 0 0 + z.2 * j.matrix hv 1 0),
           π (z.1 * j.matrix hv 0 1 + z.2 * j.matrix hv 1 1)) := by
  intro π g
  obtain ⟨P,Q,h⟩ := transportArrowJointFinite29 hv l j n
  refine ⟨P,Q,?_⟩
  intro z
  simp only [map_add, map_mul]
  exact h (π z.1, π z.2)

#print axioms transportTorsorFinite31
end Q484.Crystal
