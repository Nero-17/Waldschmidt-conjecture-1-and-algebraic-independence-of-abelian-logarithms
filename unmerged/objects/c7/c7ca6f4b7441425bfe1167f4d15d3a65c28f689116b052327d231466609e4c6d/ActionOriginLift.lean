import Q484.HeightFull.VectorOpenPoint
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull

set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] (C : AbelianVariety K)

theorem actionOriginLift (U : C.variety.left.Opens) :
    (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U ↔
    ∃ o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C U, o ≫ vectorOpenMap C U = 1 := by
  let a : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety := 1
  have ha : fieldPointArrow K ℂ ≫ a = (0 : C.pointsOver ℂ).toMul :=
    MonObj.comp_one (fieldPointArrow K ℂ)
  rw [← ha]
  change a.left ((fieldPointArrow K ℂ).left (⊥ : PrimeSpectrum ℂ)) ∈ U ↔ _
  constructor
  · intro h
    have hr : Set.range a.left ⊆ Set.range U.ι := by
      rintro _ ⟨x,rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum K) x ((fieldPointArrow K ℂ).left (⊥ : PrimeSpectrum ℂ))]
      exact ⟨⟨_,h⟩,rfl⟩
    let v := IsOpenImmersion.lift U.ι a.left hr
    have hv : v ≫ U.ι = a.left := IsOpenImmersion.lift_fac _ _ _
    have hw : v ≫ (U.ι ≫ C.variety.hom) = 𝟙 (Spec (.of K)) := by
      rw [← Category.assoc,hv]
      exact Over.w a
    exact ⟨Over.homMk v hw, Over.OverMorphism.ext hv⟩
  · rintro ⟨o,ho⟩
    have e : o.left ≫ U.ι = a.left := congrArg (fun g => g.left) ho
    rw [← e]
    exact (o.left ((fieldPointArrow K ℂ).left (⊥ : PrimeSpectrum ℂ))).property

#print axioms actionOriginLift
end Q484.HeightFull
