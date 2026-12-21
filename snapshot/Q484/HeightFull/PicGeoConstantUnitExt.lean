import Q484.HeightFull.PicGeoGlueNat

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace

theorem picGeoConstantUnitExt {K : Type} [Field K] (X : Scheme.{0})
    (b : X ⟶ Spec (.of K)) (u v : Γ(X, ⊤)ˣ)
    (localEq : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      picGeoGlueUnit V.ι u = picGeoGlueUnit V.ι v) : u = v := by
  have e : homOfVector b (fun _ : Unit => u.val) =
      homOfVector b (fun _ : Unit => v.val) := by
    apply Scheme.hom_ext_of_forall
    intro x
    obtain ⟨V,hx,h⟩ := localEq x
    refine ⟨V,hx,?_⟩
    apply AlgebraicGeometry.AffineSpace.hom_ext
    · rw [Category.assoc, Category.assoc, homOfVector_over, homOfVector_over]
    intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      homOfVector_appTop_coord, homOfVector_appTop_coord]
    exact congrArg Units.val h
  apply Units.ext
  simpa only [homOfVector_appTop_coord] using
    congrArg (fun z : X ⟶ 𝔸(Unit; Spec (.of K)) => z.appTop (coord (Spec (.of K)) ())) e

#print axioms picGeoConstantUnitExt
end Q484.HeightFull
