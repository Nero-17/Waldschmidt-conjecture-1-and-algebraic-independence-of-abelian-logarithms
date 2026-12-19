import Q484.Crystal.RefModel00Descend
import Q484.Crystal.RefModel00Small
import Q484.Crystal.RefModel00Vertex

open CategoryTheory IsLocalRing
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
universe u v
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency true

theorem refModel00Marked {C : Type u} [Category.{v} C]
    {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [CharZero K]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra k K]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (special : WeierstrassCurve.Affine (ResidueField BV) → C) :
    let ζ := σ ((-w-1)/2)
    let W := firstCMCurve ζ
    letI : W.IsElliptic := firstCMCurveEllipticN7 ζ (firstCMPlaceModel BV σ lift hlift w hw).1
    ∃ t : BV, ∃ h : (firstCMCurve t).IsElliptic, ∃ z : k, ∃ hz : z^2+z+1=0,
      let D := firstCMCurve z
      letI : D.IsElliptic := firstCMCurveEllipticN7 z hz
      let S := Discrete.mk (⟨firstCMCurve t,h⟩ : {W : WeierstrassCurve.Affine BV // W.IsElliptic})
      lift (t : L) = ζ ∧ algebraMap k K z = ζ ∧ (firstCMCurve t).Δ = 16 ∧
      (∀ X : BV, residue BV (t^2 * (X+1)) = residue BV X + 1) ∧
      S.as.val.map (lift.comp BV.toSubring.subtype) = W ∧
      (refModel00VertexRed BV special).obj S = special ⟨0,0,0,-1,0⟩ ∧
      D.map (algebraMap k K) = W ∧
      refModel00Small D W (1 ⊗ₜ[k] (traceTransportBasis D).equiv (1,0)) =
        (traceTransportBasis W).equiv (1,0) ∧
      refModel00Small D W (1 ⊗ₜ[k] (traceTransportBasis D).equiv (0,1)) =
        (traceTransportBasis W).equiv (0,1) := by
  intro ζ W
  have hv := (firstCMPlaceModel BV σ lift hlift w hw).1
  letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hv
  obtain ⟨t,h,ht,hd,hs,hg,hr⟩ := refModel00Vertex BV σ lift hlift w hw special
  obtain ⟨z,hz,hzK,hD⟩ := refModel00Descend k ζ hv
  letI := firstCMCurveEllipticN7 z hz
  exact ⟨t,h,z,hz,ht,hzK,hd,hs,hg,hr,refModel00SmallColumns (firstCMCurve z) W hD⟩

#print axioms refModel00Marked
end Q484.Crystal.NeroFirstCopy
