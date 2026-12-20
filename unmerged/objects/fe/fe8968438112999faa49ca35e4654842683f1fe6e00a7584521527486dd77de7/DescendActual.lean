import Q484.HeightFull.DescendSplit
import Q484.HeightFull.DescendCartier

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry ProductBase
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2500000

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  [IsGalois L K] [IsAlgClosed K] [CharZero K]

theorem descendActual : ActionSubDescentInput L K where
  descend fixed B Z j hj hr := by
    intro S hz hd hs
    obtain ⟨Y,i,e,hi,hy,hfst,hsnd⟩ := descendClosed B Z j hj hr hs
    have he : actionSubImage K i = S := actionSubImage_eq i e hfst hsnd
    rw [← he] at hz hd
    obtain ⟨g,c,m⟩ := descendSubgroup B Y i hi hy hz hd
    haveI : IsProper Y.hom := by
      rw [← Over.w i]
      infer_instance
    refine ⟨Y,g,c,i,m,hi,descendCartier Y,⟨?_⟩,?_⟩
    · exact (((actionSubFibreIso (K:=K) Y).symm ≪≫ e).hom.homeomorph).trans
        j.isClosedEmbedding.toIsEmbedding.toHomeomorph
    · rw [← he]
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.toMul,rfl⟩
      · rintro ⟨f,hf⟩
        exact ⟨Additive.ofMul f,Additive.toMul.injective hf⟩

#print axioms descendActual
end Q484.HeightFull

