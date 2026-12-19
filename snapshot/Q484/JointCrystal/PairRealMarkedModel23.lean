import Q484.HeightFull.ActualBostModelEmbeddedN7
import Q484.JointCrystal.ManyPairVectorModel
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.HeightGrid Q484.Height Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (E : VectorExtension A) (t : ∀ j, standardObject A e j ⟶ E.total)
    (ht : ∀ j, t j ≫ E.projection = standardMap A e j)
    (k : Fin E.degree) (c : K) (hc : c ≠ 0)
    (coeff : Fin 5 → K) (model : VectorAffineModel (A := A) e coeff)

noncomputable def pairRealMarkedData23
    (proofBase : e ≫ projection (Fin 3) K = A.variety.hom)
    (proofSection : ∀ j, t j ≫ E.projection = standardMap A e j)
    (slot : Fin E.degree) (scalar : K) (nonzero : scalar ≠ 0)
    (affine : VectorAffineModel (A := A) e coeff) : ManyNodeVectorModel K :=
  ⟨A,E,e,inferInstance,proofBase,t,proofSection,slot,scalar,nonzero,coeff,affine⟩

include ht hc model in
theorem pairRealMarkedModel23 (g₂ g₃ : K)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (base : e ≫ projection (Fin 3) K = A.variety.hom) :
    let M := pairRealMarkedData23 (A := A) e E t coeff base ht k c hc model
    M.e ≫ projection (Fin 3) K = M.A.variety.hom ∧
    Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
    (E.degree = 1 → M.E.degree = 1) := by
  exact ⟨base,image,fun hd => hd⟩

#print axioms pairRealMarkedModel23
end Q484.JointCrystal
