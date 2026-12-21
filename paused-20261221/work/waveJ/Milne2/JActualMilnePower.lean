import JResumeMilneMW
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A P : AbelianVariety K} {J : Type}
    (π : J → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : J => A.variety) P.variety π))

include h in
theorem actualMilnePowerFinite_iff [Fintype J] (j : J) (L : Type) [Field L] [Algebra K L] :
    Module.Finite ℤ (P.pointsOver L) ↔ AddGroup.FG (A.pointsOver L) := by
  constructor
  · intro hp
    letI : Module.Finite ℤ (P.pointsOver L) := hp
    exact Module.Finite.iff_addGroup_fg.mp (milnePowerFinite_descent π h j L)
  · exact milnePowerFinite π h L

theorem actualMilneDiagonal_pullback {L F : Type} [Field L] [Field F]
    [Algebra K L] [Algebra K F]
    (f : Over.mk (fieldSpecMap K F) ⟶ Over.mk (fieldSpecMap K L)) (y : A.pointsOver L) :
    Additive.ofMul (f ≫ ((milnePowerPoints π h L).symm (fun _ : J => y)).toMul) =
      (milnePowerPoints π h F).symm (fun _ : J => Additive.ofMul (f ≫ y.toMul)) :=
  milnePowerInverse_pullback π h f (fun _ : J => y)

theorem actualMilneDiagonal_order (j : J) (L : Type) [Field L] [Algebra K L]
    (n : ℕ) (y : A.pointsOver L) :
    n • (milnePowerPoints π h L).symm (fun _ : J => y) = 0 ↔ n • y = 0 := by
  have hn := milnePower_nsmul_iff π h L n ((milnePowerPoints π h L).symm (fun _ : J => y)) 0
  rw [smul_zero] at hn
  rw [hn]
  constructor
  · intro H
    simpa using H j
  · intro H i
    simpa using H

end Q484.Main
