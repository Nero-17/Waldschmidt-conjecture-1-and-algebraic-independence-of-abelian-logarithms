import Q484.HeightFull.ActualBostGeomBaseN7
import Q484.HeightFull.ActualBostGeomYonedaN7

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] (X : Over (Spec (.of K))) [GrpObj X]
  (L : Type) [Field L] [Algebra K L]
variable {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))

def actualBostAmbientForgetN7 (x : actualBostTestN7 s ⟶ ambientBase X L) :
    T ⟶ X :=
  Over.homMk (x.left ≫ pullback.fst X.hom (fieldSpecMap K L)) (by
    have h : x.left ≫ pullback.snd X.hom (fieldSpecMap K L) = s.left := Over.w x
    rw [Category.assoc,pullback.condition,← Category.assoc,h]
    exact Over.w s)

theorem actualBostAmbientForgetMulN7 (y z : actualBostTestN7 s ⟶ ambientBase X L) :
    actualBostAmbientForgetN7 X L s (y*z) =
      actualBostAmbientForgetN7 X L s y * actualBostAmbientForgetN7 X L s z := by
  let i : T ⟶ (Over.map (fieldSpecMap K L)).obj (actualBostTestN7 s) :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ s.left ≫ fieldSpecMap K L = T.hom
      rw [Category.id_comp]
      exact Over.w s)
  let e := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv (actualBostTestN7 s) X
  have hd (t : actualBostTestN7 s ⟶ ambientBase X L) :
      actualBostAmbientForgetN7 X L s t = i ≫ e.symm t := by
    apply Over.OverMorphism.ext
    change t.left ≫ pullback.fst X.hom (fieldSpecMap K L) =
      𝟙 _ ≫ t.left ≫ pullback.fst X.hom (fieldSpecMap K L)
    rw [Category.id_comp]
  have hm (a b : (Over.map (fieldSpecMap K L)).obj (actualBostTestN7 s) ⟶ X) :
      e (a*b) = e a * e b := by
    simp only [e, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
  have hs : e.symm (y*z) = e.symm y * e.symm z := by
    apply e.injective
    rw [Equiv.apply_symm_apply,hm,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [hd,hd,hd,hs,MonObj.comp_mul]


theorem actualBostAmbientInjectiveN7 :
    Function.Injective (actualBostAmbientForgetN7 X L s) := by
  intro x y h
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun t : T ⟶ X => t.left) h
  · exact (Over.w x).trans (Over.w y).symm

#print axioms actualBostAmbientForgetMulN7
end
end Q484.HeightFull

