import Q484.HeightFull.ActionCubicJin
import Q484.HeightFull.ActionBostClass
import Q484.HeightFull.VectorCubicClassical

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [CharZero K] {a b : K}

attribute [local instance] ActionJinModel.group ActionJinModel.comm

/-- The pushout property is only used on elliptic curves isomorphic to the given model. -/
def ActionJinClassification (jin : ActionJinModel a b) : Prop :=
  ∀ (A : AbelianVariety K) (e : jin.X ≅ A.variety), IsMonHom e.hom → IsMonHom e.inv →
    ActionBostClass A

theorem actionJinExists (jin : ActionJinModel a b) (fm : ActionJinClassification jin) :
    ∃ (_ : GrpObj (vectorCubic a b)) (_ : IsCommMonObj (vectorCubic a b))
      (_ : Smooth (vectorCubic a b).hom) (_ : GeometricallyConnected (vectorCubic a b).hom),
      let A := vectorCubicAbelianClassical a b (vectorCubicConnected a b)
      ActionBostClass A ∧ ∃ e : jin.X ≅ A.variety, IsMonHom e.hom ∧ IsMonHom e.inv ∧
        e.hom.left ≫ vectorCubicEmbedding a b = jin.i := by
  obtain ⟨g,c,s,h,e,he,hi,hp⟩ := actionCubicJin jin
  refine ⟨g,c,s,h,?_⟩
  let A := vectorCubicAbelianClassical a b (vectorCubicConnected a b)
  exact ⟨fm A e he hi,e,he,hi,hp⟩

theorem actionJinElim (jin : ActionJinModel a b) (fm : ActionJinClassification jin) {P : Prop}
    (step : ∀ [GrpObj (vectorCubic a b)] [IsCommMonObj (vectorCubic a b)]
      [Smooth (vectorCubic a b).hom] [GeometricallyConnected (vectorCubic a b).hom],
      let A := vectorCubicAbelianClassical a b (vectorCubicConnected a b)
      ActionBostClass A → P) : P := by
  obtain ⟨g,c,s,h,cl,_⟩ := actionJinExists jin fm
  exact step cl

#print axioms actionJinExists
#print axioms actionJinElim
end Q484.HeightFull
