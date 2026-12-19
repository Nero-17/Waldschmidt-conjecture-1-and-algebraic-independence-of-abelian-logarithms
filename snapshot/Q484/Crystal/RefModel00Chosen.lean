import Q484.Crystal.RefModel00Vertex
import Q484.Crystal.RefModel00Chart

open CategoryTheory IsLocalRing
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true

def refModel00Short (k : Type) [Field k] {L : Type} [Field L] (BV : ValuationSubring L) :
    (Discrete {W : WeierstrassCurve.Affine BV // W.IsElliptic})ᵒᵖ ⥤ ModuleCat.{0} k :=
  (Functor.const _).obj (ModuleCat.of k (k × k))

theorem refModel00Chosen {C : Type u} [Category.{v} C]
    {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [CharZero K]
    (k : Type) [Field k] [Algebra k K]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (special : WeierstrassCurve.Affine (ResidueField BV) → C) :
    let ζ := σ ((-w-1)/2)
    let E := firstCMCurve ζ
    letI : E.IsElliptic := firstCMCurveEllipticN7 ζ (firstCMPlaceModel BV σ lift hlift w hw).1
    ∃ t : BV, ∃ h : (firstCMCurve t).IsElliptic,
      let S := Discrete.mk (⟨firstCMCurve t,h⟩ : {W : WeierstrassCurve.Affine BV // W.IsElliptic})
      lift (t : L) = ζ ∧ (firstCMCurve t).Δ = 16 ∧
      (∀ X : BV, residue BV (t^2 * (X+1)) = residue BV X + 1) ∧
      S.as.val.map (lift.comp BV.toSubring.subtype) = E ∧
      ∃ _ : (refModel00VertexRed BV special).obj S ≅ special ⟨0,0,0,-1,0⟩,
      ∃ a : (refModel00Short k BV ⋙ specialN7Extend k K).obj (Opposite.op S) ≃ₗ[K]
          (curveCech K E.CoordinateRing (pdInfinityRing E) (pdAffineIntersection E)).homology,
        a (1 ⊗ₜ[k] ((1,0) : k × k)) = (traceTransportBasis E).equiv (1,0) ∧
        a (1 ⊗ₜ[k] ((0,1) : k × k)) = (traceTransportBasis E).equiv (0,1) := by
  intro ζ E
  letI : E.IsElliptic := firstCMCurveEllipticN7 ζ (firstCMPlaceModel BV σ lift hlift w hw).1
  obtain ⟨t,h,ht,hd,hs,hg,hr⟩ := refModel00Vertex BV σ lift hlift w hw special
  let S := Discrete.mk (⟨firstCMCurve t,h⟩ : {W : WeierstrassCurve.Affine BV // W.IsElliptic})
  exact ⟨t,h,ht,hd,hs,hg,eqToIso hr,
    refModel00Chart (refModel00Short k BV) S (LinearEquiv.refl k (k × k)) E,
    refModel00Chart_columns (refModel00Short k BV) S (LinearEquiv.refl k (k × k)) E⟩

#print axioms refModel00Chosen
end
end Q484.Crystal.NeroFirstCopy
