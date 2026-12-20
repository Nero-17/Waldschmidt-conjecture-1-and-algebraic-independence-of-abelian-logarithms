import Q484.HeightFull.N6OriginRepresentative
import Q484.HeightFull.VectorCubicEquiv
import Q484.HeightFull.ActionArchInput
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
theorem n6OriginJinRep {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (i : jin.X ≅ A.variety) [IsMonHom i.inv] (hi : i.hom.left ≫ e = jin.i)
    (law : ActionArchLaw g₂ g₃ jin) (σ : K →+* ℂ) :
    letI := σ.toAlgebra
    N6OriginRepresentative (A:=A) e := by
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  let W := ((markedShort g₂ g₃).baseChange K).baseChange ℂ
  have add := actionArchJinLaw (A:=A) jin e i hi W.toProjective (law σ)
  obtain ⟨u,rep⟩ := vectorCubicEquiv (A:=A) (F:=K) e (markedShort g₂ g₃) he image rfl rfl rfl add
  exact ⟨W,inferInstance,u,rep⟩

#print axioms n6OriginJinRep
end Q484.HeightFull
