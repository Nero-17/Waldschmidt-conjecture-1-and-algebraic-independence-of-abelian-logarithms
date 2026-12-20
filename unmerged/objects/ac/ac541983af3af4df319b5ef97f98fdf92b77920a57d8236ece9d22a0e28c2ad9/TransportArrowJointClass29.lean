import Q484.CrystalFull.TransportArrowPairRead20
import Q484.CrystalFull.TransportArrowPerRow28
namespace Q484.Crystal
open Filter

section
variable {R : Type*} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {N q : ℕ} {A B W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]

def transportArrowJointClass29
    (P : TraceFrobAction g N A W q) (Q : TraceFrobAction g N B W q)
    (x y : R × R) : Prop :=
  ∃ w : (curveCech R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology,
    (traceTransportBasis A).equiv x = P.cover.homologyMap P.start P.stop w ∧
    (traceTransportBasis B).equiv y = Q.cover.homologyMap Q.start Q.stop w

theorem jointClassCoords29
    (P : TraceFrobAction g N A W q) (Q : TraceFrobAction g N B W q)
    (x y : R × R) (h : transportArrowJointClass29 P Q x y) :
    ∃ z, x = P.coords z ∧ y = Q.coords z := by
  obtain ⟨w,hl,hr⟩ := h
  refine ⟨(traceTransportBasis W).equiv.symm w,?_,?_⟩
  · apply (traceTransportBasis A).equiv.injective
    simp only [TraceFrobAction.coords,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact hl
  · apply (traceTransportBasis B).equiv.injective
    simp only [TraceFrobAction.coords,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact hr

#print axioms jointClassCoords29
end

variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_joint_class29 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (event : ∀ᶠ m : ℕ in atTop, ∃ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
    (k : TraceFrobRelated p (r*m) C Z) (t : TraceFrobRelated p (r*m) D Z),
    IsUnit ((l.matrix hv).map ι) ∧ IsUnit ((k.matrix hv).map ι) ∧
    (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b) ∧
    (k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d) ∧
    ∀ n : ℕ, let π := Ideal.Quotient.mk (J^(n+1))
      let g := traceTransportPadicPD p (R ⧸ J^(n+1))
      ∀ v, v = (1,0) ∨ v = (0,1) → ∃ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^(r*m)))
        (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^(r*m)))
        (U : TraceFrobAction g (p^(n+1)) (C.map π) (Z.map π) (p^(r*m)))
        (V : TraceFrobAction g (p^(n+1)) (D.map π) (Z.map π) (p^(r*m))), transportArrowJointClass29 P Q
        ((U.coords v).1 * (X.map π) 0 0 + (U.coords v).2 * (X.map π) 1 0,
         (U.coords v).1 * (X.map π) 0 1 + (U.coords v).2 * (X.map π) 1 1)
        ((V.coords v).1 * (Y.map π) 0 0 + (V.coords v).2 * (Y.map π) 1 0,
         (V.coords v).1 * (Y.map π) 0 1 + (V.coords v).2 * (Y.map π) 1 1) ) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  obtain ⟨m,l,j,k,t,hl,hk,el,ek,sq⟩ := event.exists
  refine transport_arrow_per_row28 (p:=p) (r:=r*m) (A:=A) (B:=B) (C:=C) (D:=D) (W:=W) (Z:=Z)
    hv ι X Y S T a b c d hs ht l j k t hl hk el ek ?_
  intro n π g v hv'
  refine Exists.imp ?_ (sq n v hv')
  intro P hP
  refine Exists.imp ?_ hP
  intro Q hQ
  refine Exists.imp ?_ hQ
  intro U hU
  refine Exists.imp ?_ hU
  intro V hV
  exact jointClassCoords29 P Q _ _ hV

#print axioms transport_arrow_joint_class29
end Q484.Crystal

