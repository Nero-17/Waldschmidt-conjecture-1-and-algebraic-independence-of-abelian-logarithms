import Q484.HeightFull.ActualBostGeomHomN7
import Q484.TangentBase.Group
import Q484.Spread.Connected

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] (A : AbelianVariety K)
  (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

def actualBostGeomBaseN7 : AbelianVariety L where
  variety := ambientBase A.variety L
  group := ambientBaseGrpObj
  comm := ambientBaseComm
  smooth := by
    change Smooth (pullback.snd A.variety.hom (fieldSpecMap K L))
    infer_instance
  proper := by
    change IsProper (pullback.snd A.variety.hom (fieldSpecMap K L))
    infer_instance
  connected := Q484.Spread.baseChangeConnected L A

variable {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))

def actualBostGeomForgetN7 (x : actualBostTestN7 s ⟶ (actualBostGeomBaseN7 A L).variety) :
    T ⟶ A.variety :=
  Over.homMk (x.left ≫ pullback.fst A.variety.hom (fieldSpecMap K L)) (by
    have h : x.left ≫ pullback.snd A.variety.hom (fieldSpecMap K L) = s.left := Over.w x
    rw [Category.assoc,pullback.condition,← Category.assoc,h]
    exact Over.w s)

theorem actualBostGeomForgetMulN7 (y z : actualBostTestN7 s ⟶ (actualBostGeomBaseN7 A L).variety) :
    actualBostGeomForgetN7 A L s (y*z) =
      actualBostGeomForgetN7 A L s y * actualBostGeomForgetN7 A L s z := by
  let i : T ⟶ (Over.map (fieldSpecMap K L)).obj (actualBostTestN7 s) :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ s.left ≫ fieldSpecMap K L = T.hom
      rw [Category.id_comp]
      exact Over.w s)
  let e := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv (actualBostTestN7 s) A.variety
  have hd (t : actualBostTestN7 s ⟶ (actualBostGeomBaseN7 A L).variety) :
      actualBostGeomForgetN7 A L s t = i ≫ e.symm t := by
    apply Over.OverMorphism.ext
    change t.left ≫ pullback.fst A.variety.hom (fieldSpecMap K L) =
      𝟙 _ ≫ t.left ≫ pullback.fst A.variety.hom (fieldSpecMap K L)
    rw [Category.id_comp]
  have hm (a b : (Over.map (fieldSpecMap K L)).obj (actualBostTestN7 s) ⟶ A.variety) :
      e (a*b) = e a * e b := by
    simp only [e, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
  have hs : e.symm (y*z) = e.symm y * e.symm z := by
    apply e.injective
    rw [Equiv.apply_symm_apply,hm,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [hd,hd,hd,hs,MonObj.comp_mul]

def actualBostGeomBaseMapN7 :
    (actualBostTestN7 s ⟶ (actualBostGeomBaseN7 A L).variety) →* (T ⟶ A.variety) where
  toFun := actualBostGeomForgetN7 A L s
  map_mul' := actualBostGeomForgetMulN7 A L s
  map_one' := by
    let f := actualBostGeomForgetN7 A L s
    have h : f 1 = f 1 * f 1 := by
      simpa only [one_mul] using actualBostGeomForgetMulN7 A L s 1 1
    exact mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [← h,mul_one])

#print axioms actualBostGeomBaseMapN7
end
end Q484.HeightFull

