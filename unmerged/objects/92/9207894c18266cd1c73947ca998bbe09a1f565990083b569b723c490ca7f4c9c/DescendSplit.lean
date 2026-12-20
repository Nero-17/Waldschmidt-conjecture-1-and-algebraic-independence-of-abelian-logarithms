import Q484.HeightFull.DescendModel
import Q484.HeightFull.DescendLift
import Q484.HeightFull.DescendImage
import Q484.HeightFull.DescendIso
import Q484.HeightFull.DescendBase
import Q484.HeightFull.DescendRange
import Q484.HeightFull.DescendStable
import Q484.HeightFull.DescendSupport
import Q484.HeightFull.DescendOrbit

namespace Q484.HeightFull
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProductBase
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  [IsGalois L K] [IsAlgClosed K] [CharZero K]

theorem descendClosed :
    ∀ (B : AbelianVariety L) (Z : Scheme) (j : Z ⟶ pullback B.variety.hom (fieldSpecMap L K)),
    IsClosedImmersion j → IsReduced Z →
    let S := baseSupport B K ⁻¹' Set.range j
    (∀ σ : K ≃ₐ[L] K, ∀ y, σ • y ∈ S ↔ y ∈ S) →
    ∃ (Y : Over (Spec (.of L))) (i : Y ⟶ B.variety)
      (e : pullback Y.hom (fieldSpecMap L K) ≅ Z),
      IsClosedImmersion i.left ∧ IsReduced Y.left ∧
      e.hom ≫ j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i.left ∧
      e.hom ≫ j ≫ pullback.snd _ _ = pullback.snd _ _ := by
    intro B Z j hj hr
    intro S hs
    obtain ⟨Y,i,hi,hy,hW⟩ := descendModel B _ (descendImage (B:=B) j)
    have hp : IsProper Y.hom := by rw [← Over.w i]; infer_instance
    have hbase := descendBase Y K
    have h : Set.range j = Set.range (descendBaseMap K (B:=B) i) := by
      apply descendSupport B K (Scheme.Hom.isClosedEmbedding j).isClosed_range
        (Scheme.Hom.isClosedEmbedding _).isClosed_range
      rw [descendBaseMap_range,hW]
      exact descendStable (j:=j) hs (descendOrbit B)
    obtain ⟨e,he⟩ := descendIso (descendBaseMap K (B:=B) i) j h.symm
    refine ⟨Y,i,e,hi,hy,?_,?_⟩
    · rw [← Category.assoc,he,descendBaseMap_fst]
    · rw [← Category.assoc,he,descendBaseMap_snd]

theorem descendSplit (cartier : ∀ (Y : Over (Spec (.of L))) [GrpObj Y] [IsProper Y.hom],
    Smooth Y.hom) : ActionSubSplitInput L K where
  cartier := cartier
  subgroup B Y i hi hy hz hd := descendSubgroup B Y i hi hy hz hd
  closedDescent _ := descendClosed

#print axioms descendClosed
#print axioms descendSplit
end Q484.HeightFull
