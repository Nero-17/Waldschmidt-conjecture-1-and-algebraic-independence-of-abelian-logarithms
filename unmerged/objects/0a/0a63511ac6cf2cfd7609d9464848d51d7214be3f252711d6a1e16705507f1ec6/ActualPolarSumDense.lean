import Q484.HeightFull.ActualComplexTestShear
open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ]
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)
variable {X B : Over (Spec (CommRingCat.of K))} [GrpObj B]

omit [GrpObj B] in
theorem polarSumPreimage (f : X ⟶ B) [Smooth f.left] (W : B.left.Opens)
    (hd : Dense (W : Set B.left)) : Dense ((f.left ⁻¹ᵁ W : X.left.Opens) : Set X.left) := by
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨_,⟨x,hx,rfl⟩,hw⟩ := dense_iff_inter_open.mp hd _ (f.left.isOpenMap U hu) (hn.image f.left)
  exact ⟨x,hx,hw⟩

theorem polarSumDense (π : X ⟶ B) [Smooth π.left] [Smooth X.hom] [IsCommMonObj B]
    (W : B.left.Opens) (hd : Dense (W : Set B.left))
    {T : D₀} [LocallyOfFiniteType T.hom] (j : T ⟶ X ⊗ X) [IsOpenImmersion j.left]
    (h : (Over.mk (fieldSpecMap K ℂ) ⟶ T) → Prop)
    (ok : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      let x := p ≫ j ≫ fst X X ≫ π
      let y := p ≫ j ≫ snd X X ≫ π
      x.left (⊥ : PrimeSpectrum ℂ) ∈ W →
      y.left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (x * y).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (x / y).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      h p) : ComplexTest h := by
  haveI := actualAffineCoordinateSmoothProduct X X
  haveI : Smooth (fst X X).left := inferInstanceAs (Smooth (Limits.pullback.fst X.hom X.hom))
  haveI : Smooth (snd X X).left := inferInstanceAs (Smooth (Limits.pullback.snd X.hom X.hom))
  haveI : Smooth (fst X X ≫ π).left := inferInstanceAs (Smooth ((fst X X).left ≫ π.left))
  haveI : Smooth (snd X X ≫ π).left := inferInstanceAs (Smooth ((snd X X).left ≫ π.left))
  let a := (fst X X ≫ π) * (snd X X ≫ π)
  let b := (fst X X ≫ π) * (snd X X ≫ π⁻¹)
  haveI : Smooth a.left := axesSmooth π π
  haveI : Smooth b.left := axesSmooth π π⁻¹

  let x := fst X X ≫ π
  let y := snd X X ≫ π
  have hdense := (axesMeet (axesPreimage x W hd) (axesMeet (axesPreimage y W hd) (axesMeet (axesPreimage a W hd) (axesPreimage b W hd))))
  refine complexTestOpen h _ (polarSumPreimage j _ hdense) ?_
  intro p hp
  rcases hp with ⟨hx,hy,hxy,hdx⟩
  apply ok p
  · change (p ≫ j ≫ x).left (⊥ : PrimeSpectrum ℂ) ∈ W at hx
    exact hx
  · change (p ≫ j ≫ y).left (⊥ : PrimeSpectrum ℂ) ∈ W at hy
    exact hy
  · change (p ≫ j ≫ a).left (⊥ : PrimeSpectrum ℂ) ∈ W at hxy
    simpa only [a,b,x,y,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hxy
  · change (p ≫ j ≫ b).left (⊥ : PrimeSpectrum ℂ) ∈ W at hdx
    simpa only [a,b,x,y,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hdx
#print axioms polarSumDense
end Q484.HeightFull.ActualVectorAtlas

