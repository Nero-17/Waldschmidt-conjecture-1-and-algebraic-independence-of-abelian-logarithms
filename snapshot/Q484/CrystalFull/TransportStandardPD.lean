import Q484.CrystalFull.TransportPrimitiveUnique
import Q484.Crystal.TraceTransportFrobSpec
import Q484.Crystal.TraceTransportBasis

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
    {N q : ℕ} {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

def standardPDRead (P : TraceFrobAction g N A W q) (v w : R × R) : Prop :=
  let z := ((traceTransportBasis W).vector v).val
  let i := P.cover.l P.start
  let j := P.cover.r P.stop
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
  ∃ (K : Ideal (pdAffineIntersection A)) (d : DividedPowers K)
    (pos : 0 < N) (hs : (N : pdAffineIntersection A) = 0)
    (H : TraceChartSystem P.cover.both K d pos hs)
    (k : TraceFrobU D₀ A W q ⊕ TraceFrobV D₀ A W q)
    (F : (pdAffineIntersection A)[X]) (J : ℕ →₀ pdAffineIntersection A)
    (u : pdAffineIntersection A) (b : A.CoordinateRing × pdInfinityRing A),
    K = D₀.map (algebraMap R (pdAffineIntersection A)) ∧
    g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)) ∧
    traceTruncForm hs (H.atlas.path k) ω =
      AdjoinRoot.mk (X^N : (pdAffineIntersection A)[X]) F ∧
    J 0 = 0 ∧ (∀ m : ℕ, J (m+1) = F.coeff m * (m.factorial : pdAffineIntersection A)) ∧
    u = pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) J -
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) J ∧
    ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),
      P.cover.both.f i z.2 - u) - ((traceTransportBasis A).vector w).val =
        kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) b

theorem standardPDRead.eq (P : TraceFrobAction g N A W q) (v w : R × R) :
    standardPDRead P v w →
      P.cover.homologyMap P.start P.stop ((traceTransportBasis W).equiv v) =
        (traceTransportBasis A).equiv w := by
  rintro ⟨K,d,pos,hs,H,k,F,J,u,b,_,_,hF,hz,hc,hu,hb⟩
  have eu := H.integral_primitive_unique k (P.cover.l P.start) (P.cover.r P.stop)
    _ F hF J hz hc u hu
  rw [eu] at hb
  let Z := cechBoundaries (kahlerTotalD R A.CoordinateRing (pdInfinityRing A)
    (pdAffineIntersection A)) _ (kahlerTotalSquare R A.CoordinateRing (pdInfinityRing A)
      (pdAffineIntersection A))
  apply (curveCechForms R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)).injective
  unfold PrimitiveCover.homologyMap TraceCechBasis.equiv
  simp only [LinearEquiv.trans_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  change Submodule.Quotient.mk (p := Z)
    (P.cover.cycles P.start P.stop ((traceTransportBasis W).vector v)) =
      Submodule.Quotient.mk ((traceTransportBasis A).vector w)
  rw [Submodule.Quotient.eq]
  exact ⟨b,Subtype.ext hb.symm⟩

#print axioms standardPDRead.eq
end Q484.CrystalFull
