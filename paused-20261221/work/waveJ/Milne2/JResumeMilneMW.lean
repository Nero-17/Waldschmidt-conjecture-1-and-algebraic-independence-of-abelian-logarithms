import JMilne2Power
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A P : AbelianVariety K} {J : Type}
    (π : J → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : J => A.variety) P.variety π))

include h in
theorem milnePowerFinite [Fintype J] (L : Type) [Field L] [Algebra K L]
    (mw : AddGroup.FG (A.pointsOver L)) : Module.Finite ℤ (P.pointsOver L) := by
  letI : Module.Finite ℤ (A.pointsOver L) := Module.Finite.iff_addGroup_fg.mpr mw
  let e : (J → A.pointsOver L) ≃ₗ[ℤ] P.pointsOver L := (milnePowerPoints π h L).symm.toIntLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

include h in
theorem milnePowerFinite_descent (j : J) (L : Type) [Field L] [Algebra K L]
    [Module.Finite ℤ (P.pointsOver L)] : Module.Finite ℤ (A.pointsOver L) := by
  let e := milnePowerPoints π h L
  let f : P.pointsOver L →ₗ[ℤ] A.pointsOver L :=
    (LinearMap.proj j).comp e.toIntLinearEquiv.toLinearMap
  apply Module.Finite.of_surjective f
  intro a
  refine ⟨e.symm (fun _ => a), ?_⟩
  change e (e.symm (fun _ => a)) j = a
  rw [e.apply_symm_apply]

theorem milnePowerInverse_pullback {L F : Type} [Field L] [Field F]
    [Algebra K L] [Algebra K F]
    (f : Over.mk (fieldSpecMap K F) ⟶ Over.mk (fieldSpecMap K L))
    (y : J → A.pointsOver L) :
    Additive.ofMul (f ≫ ((milnePowerPoints π h L).symm y).toMul) =
      (milnePowerPoints π h F).symm (fun i => Additive.ofMul (f ≫ (y i).toMul)) := by
  apply (milnePowerPoints π h F).injective
  funext i
  rw [milnePowerPoints_pullback]
  simp only [AddEquiv.apply_symm_apply]

theorem milnePower_nsmul_iff (L : Type) [Field L] [Algebra K L]
    (n : ℕ) (x y : P.pointsOver L) :
    n • x = n • y ↔ ∀ j, n • milnePowerPoints π h L x j = n • milnePowerPoints π h L y j := by
  rw [← (milnePowerPoints π h L).injective.eq_iff, map_nsmul, map_nsmul]
  exact funext_iff

end Q484.Main



