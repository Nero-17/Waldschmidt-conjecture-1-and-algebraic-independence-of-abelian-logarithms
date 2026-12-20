import Q484.HeightFull.ActualPolarSumDense
import Q484.HeightFull.ActualComplexTestPolar
open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [Algebra K ℂ]
theorem actualPolarSumMeet (A : AbelianVariety K) [Smooth A.variety.hom]
    (O : A.variety.left.Opens) (hd : Dense (O : Set A.variety.left))
    (L : (A.variety ⊗ A.variety).left.Opens) :
    ComplexTest (fun w : Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk (L.ι ≫ (A.variety ⊗ A.variety).hom) =>
      ∃ P Q : A.pointsOver ℂ,
        (w.left ≫ L.ι) ≫ (fst A.variety A.variety).left = P.toMul.left ∧
        (w.left ≫ L.ι) ≫ (snd A.variety A.variety).left = Q.toMul.left ∧
        P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧
        Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧
        (P+Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧
        (P-Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O) := by
  let j : Over.mk (L.ι ≫ (A.variety ⊗ A.variety).hom) ⟶ A.variety ⊗ A.variety := Over.homMk L.ι
  haveI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion L.ι)
  haveI := actualAffineCoordinateSmoothProduct A.variety A.variety
  haveI : LocallyOfFiniteType (Over.mk (L.ι ≫ (A.variety ⊗ A.variety).hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (L.ι ≫ (A.variety ⊗ A.variety).hom))
  haveI : Smooth (𝟙 A.variety : A.variety ⟶ A.variety).left := inferInstanceAs (Smooth (𝟙 A.variety.left))
  refine polarSumDense (𝟙 A.variety) O hd j _ ?_
  intro w
  simp only [Category.comp_id]
  intro a b c d
  refine ⟨Additive.ofMul (w ≫ j ≫ fst A.variety A.variety),
    Additive.ofMul (w ≫ j ≫ snd A.variety A.variety),?_,?_,a,b,c,d⟩
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _
#print axioms actualPolarSumMeet
end Q484.HeightFull

