import Q484.Refs25.Torsion
import Q484.Main.CharacterIntroduction25
import Q484.Refs25.IsogenyDegree

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A P : AbelianVariety K} {J : Type}
    (π : J → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : J => A.variety) P.variety π))

noncomputable def milnePowerPoints (L : Type) [Field L] [Algebra K L] :
    P.pointsOver L ≃+ (J → A.pointsOver L) where
  toFun x i := Additive.ofMul (x.toMul ≫ π i)
  invFun y := Additive.ofMul (Fan.IsLimit.lift h (fun i => (y i).toMul))
  left_inv x := by
    apply congrArg Additive.ofMul
    apply Fan.IsLimit.hom_ext h
    intro i
    exact Fan.IsLimit.fac h (fun j => x.toMul ≫ π j) i
  right_inv y := by
    funext i
    exact congrArg Additive.ofMul (Fan.IsLimit.fac h (fun j => (y j).toMul) i)
  map_add' x y := by
    funext i
    exact map_add (mapFieldPoints (π i)) x y

theorem milnePowerPoints_pullback {L F : Type} [Field L] [Field F]
    [Algebra K L] [Algebra K F]
    (f : Over.mk (fieldSpecMap K F) ⟶ Over.mk (fieldSpecMap K L))
    (x : P.pointsOver L) (i : J) :
    milnePowerPoints π h F (Additive.ofMul (f ≫ x.toMul)) i =
      Additive.ofMul (f ≫ (milnePowerPoints π h L x i).toMul) :=
  congrArg Additive.ofMul (Category.assoc f x.toMul (π i))

end Q484.Main


