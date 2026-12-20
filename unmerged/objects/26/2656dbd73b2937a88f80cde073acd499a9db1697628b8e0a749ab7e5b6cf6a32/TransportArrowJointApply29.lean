import Q484.CrystalFull.TransportArrowJointFinite29
import Q484.CrystalFull.TransportArrowJointRead28
namespace Q484.Crystal
open Filter
variable {R : Type} {K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5000000

theorem transport_arrow_joint_apply29 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (event : ∀ᶠ m : ℕ in atTop, ∃ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
    (k : TraceFrobRelated p (r*m) C Z) (t : TraceFrobRelated p (r*m) D Z),
    IsUnit ((l.matrix hv).map ι) ∧ IsUnit ((k.matrix hv).map ι) ∧
    (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b) ∧
    (k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d) ∧
    ∀ n : ℕ, let π := Ideal.Quotient.mk (J^(n+1))
      let g := traceTransportPadicPD p (R ⧸ J^(n+1))
      ∀ v, v = (1,0) ∨ v = (0,1) → ∃ (U : TraceFrobAction g (p^(n+1)) (C.map π) (Z.map π) (p^(r*m)))
        (V : TraceFrobAction g (p^(n+1)) (D.map π) (Z.map π) (p^(r*m))), ∃ z : (R ⧸ J^(n+1)) × (R ⧸ J^(n+1)),
        ((U.coords v).1 * (X.map π) 0 0 + (U.coords v).2 * (X.map π) 1 0,
         (U.coords v).1 * (X.map π) 0 1 + (U.coords v).2 * (X.map π) 1 1) =
          (z.1 * π (l.matrix hv 0 0) + z.2 * π (l.matrix hv 1 0),
           z.1 * π (l.matrix hv 0 1) + z.2 * π (l.matrix hv 1 1)) ∧
        ((V.coords v).1 * (Y.map π) 0 0 + (V.coords v).2 * (Y.map π) 1 0,
         (V.coords v).1 * (Y.map π) 0 1 + (V.coords v).2 * (Y.map π) 1 1) =
          (z.1 * π (j.matrix hv 0 0) + z.2 * π (j.matrix hv 1 0),
           z.1 * π (j.matrix hv 0 1) + z.2 * π (j.matrix hv 1 1)) ) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  apply transport_arrow_joint_read28 (r:=r) (A:=A) (B:=B) (C:=C) (D:=D) (W:=W) (Z:=Z)
    hv ι X Y S T a b c d hs ht
  filter_upwards [event] with m hm
  obtain ⟨l,j,k,t,hl,hk,el,ek,sq⟩ := hm
  refine ⟨l,j,k,t,hl,hk,el,ek,?_⟩
  intro n π g
  obtain ⟨P,Q,h⟩ := transportArrowJointFinite29 (p:=p) (r:=r*m) (A:=A) (B:=B) (W:=W) hv l j n
  intro v hv'
  obtain ⟨U,V,z,hx,hy⟩ := sq n v hv'
  refine ⟨P,Q,U,V,?_⟩
  exact (congrArg₂ (transportArrowJointData28 P Q) hx hy).mpr (h z)

#print axioms transport_arrow_joint_apply29
end Q484.Crystal
