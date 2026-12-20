import Q484.Division.GoodModel
import Q484.HeightFull.ActionCubicJin
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Geometry Q484.Division
attribute [local instance] ActionJinModel.group ActionJinModel.comm
  GoodModel.group GoodModel.comm GoodModel.smooth GoodModel.proper GoodModel.hom
variable {K : Type} [Field K] [NumberField K]
set_option maxHeartbeats 1800000

theorem entry75GoodIso {A B : AbelianVariety K} (i : B.variety ≅ A.variety)
    (hi : IsMonHom i.hom) (h : milneGoodModel A) : milneGoodModel B := by
  obtain ⟨U,⟨M⟩⟩ := h
  exact ⟨U,⟨{ generic := M.generic
              overBase := M.overBase
              model := M.model
              connected := M.connected
              comparison := i ≪≫ M.comparison
              hom := show IsMonHom (i.hom ≫ M.comparison.hom) from inferInstance }⟩⟩

theorem entry75JinGood {a b : K} (jin : ActionJinModel a b)
    (A₀ : AbelianVariety K) (j : jin.X ≅ A₀.variety) (hj : IsMonHom j.hom)
    (good : milneGoodModel A₀)
    (A : AbelianVariety K) (i : jin.X ≅ A.variety) (hi : IsMonHom i.inv) :
    milneGoodModel A :=
  entry75GoodIso (i.symm ≪≫ j) (show IsMonHom (i.inv ≫ j.hom) from inferInstance) good

#print axioms entry75GoodIso
#print axioms entry75JinGood
end Q484.JointCrystal

