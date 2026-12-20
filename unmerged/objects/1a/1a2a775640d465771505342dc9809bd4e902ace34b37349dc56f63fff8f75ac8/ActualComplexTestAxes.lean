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

theorem complexTestPair (π : X ⟶ B) [Smooth π.left] [Smooth X.hom] [IsCommMonObj B]
    (W : B.left.Opens) (hd : Dense (W : Set B.left))
    (h : (Over.mk (fieldSpecMap K ℂ) ⟶ (X ⊗ X)) → Prop)
    (ok : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ (X ⊗ X),
      let x := p ≫ fst X X ≫ π
      let y := p ≫ snd X X ≫ π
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
  refine complexTestOpen h _ hdense ?_
  intro p hp
  rcases hp with ⟨hx,hy,hxy,hdx⟩
  apply ok p
  · change (p ≫ x).left (⊥ : PrimeSpectrum ℂ) ∈ W at hx
    exact hx
  · change (p ≫ y).left (⊥ : PrimeSpectrum ℂ) ∈ W at hy
    exact hy
  · change (p ≫ a).left (⊥ : PrimeSpectrum ℂ) ∈ W at hxy
    simpa only [a,b,x,y,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hxy
  · change (p ≫ b).left (⊥ : PrimeSpectrum ℂ) ∈ W at hdx
    simpa only [a,b,x,y,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hdx
#print axioms complexTestPair

theorem complexTestTriple (π : X ⟶ B) [Smooth π.left] [Smooth X.hom] [IsCommMonObj B]
    (W : B.left.Opens) (hd : Dense (W : Set B.left))
    (h : (Over.mk (fieldSpecMap K ℂ) ⟶ ((X ⊗ X) ⊗ X)) → Prop)
    (ok : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ ((X ⊗ X) ⊗ X),
      let x := p ≫ fst (X ⊗ X) X ≫ fst X X ≫ π
      let y := p ≫ fst (X ⊗ X) X ≫ snd X X ≫ π
      let z := p ≫ snd (X ⊗ X) X ≫ π
      x.left (⊥ : PrimeSpectrum ℂ) ∈ W →
      y.left (⊥ : PrimeSpectrum ℂ) ∈ W →
      z.left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (x * y).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (y * z).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (x * y * z).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (x / y).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (y / z).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      ((x * y) / z).left (⊥ : PrimeSpectrum ℂ) ∈ W →
      (x / (y * z)).left (⊥ : PrimeSpectrum ℂ) ∈ W →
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
  haveI := actualAffineCoordinateSmoothProduct (X ⊗ X) X
  haveI : Smooth (fst (X ⊗ X) X).left := inferInstanceAs (Smooth (Limits.pullback.fst (X ⊗ X).hom X.hom))
  haveI : Smooth (snd (X ⊗ X) X).left := inferInstanceAs (Smooth (Limits.pullback.snd (X ⊗ X).hom X.hom))
  haveI : Smooth (fst (X ⊗ X) X ≫ (fst X X ≫ π)).left := inferInstanceAs (Smooth ((fst (X ⊗ X) X).left ≫ (fst X X ≫ π).left))
  haveI : Smooth (fst (X ⊗ X) X ≫ (snd X X ≫ π)).left := inferInstanceAs (Smooth ((fst (X ⊗ X) X).left ≫ (snd X X ≫ π).left))
  haveI : Smooth (fst (X ⊗ X) X ≫ a).left := inferInstanceAs (Smooth ((fst (X ⊗ X) X).left ≫ a.left))
  haveI : Smooth (fst (X ⊗ X) X ≫ b).left := inferInstanceAs (Smooth ((fst (X ⊗ X) X).left ≫ b.left))
  haveI : Smooth (snd (X ⊗ X) X ≫ π).left := inferInstanceAs (Smooth ((snd (X ⊗ X) X).left ≫ π.left))
  haveI := axesSmooth (snd X X ≫ π) π
  haveI := axesSmooth a π
  haveI := axesSmooth (snd X X ≫ π) π⁻¹
  haveI := axesSmooth a π⁻¹
  haveI := axesSmooth b π⁻¹
  let x := fst (X ⊗ X) X ≫ fst X X ≫ π
  let y := fst (X ⊗ X) X ≫ snd X X ≫ π
  let z := snd (X ⊗ X) X ≫ π
  have hdense := (axesMeet (axesPreimage x W hd) (axesMeet (axesPreimage y W hd) (axesMeet (axesPreimage z W hd) (axesMeet (axesPreimage (fst (X ⊗ X) X ≫ a) W hd) (axesMeet (axesPreimage (y * z) W hd) (axesMeet (axesPreimage ((fst (X ⊗ X) X ≫ a) * z) W hd) (axesMeet (axesPreimage (fst (X ⊗ X) X ≫ b) W hd) (axesMeet (axesPreimage (y * (snd (X ⊗ X) X ≫ π⁻¹)) W hd) (axesMeet (axesPreimage ((fst (X ⊗ X) X ≫ a) * (snd (X ⊗ X) X ≫ π⁻¹)) W hd) (axesPreimage ((fst (X ⊗ X) X ≫ b) * (snd (X ⊗ X) X ≫ π⁻¹)) W hd))))))))))
  refine complexTestOpen h _ hdense ?_
  intro p hp
  rcases hp with ⟨hx,hy,hz,hxy,hyz,hxyz,hdx,hdy,hdz,hdt⟩
  apply ok p
  · change (p ≫ x).left (⊥ : PrimeSpectrum ℂ) ∈ W at hx
    exact hx
  · change (p ≫ y).left (⊥ : PrimeSpectrum ℂ) ∈ W at hy
    exact hy
  · change (p ≫ z).left (⊥ : PrimeSpectrum ℂ) ∈ W at hz
    exact hz
  · change (p ≫ (fst (X ⊗ X) X ≫ a)).left (⊥ : PrimeSpectrum ℂ) ∈ W at hxy
    simpa only [a,b,x,y,z,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hxy
  · change (p ≫ (y * z)).left (⊥ : PrimeSpectrum ℂ) ∈ W at hyz
    simpa only [a,b,x,y,z,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hyz
  · change (p ≫ ((fst (X ⊗ X) X ≫ a) * z)).left (⊥ : PrimeSpectrum ℂ) ∈ W at hxyz
    simpa only [a,b,x,y,z,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hxyz
  · change (p ≫ (fst (X ⊗ X) X ≫ b)).left (⊥ : PrimeSpectrum ℂ) ∈ W at hdx
    simpa only [a,b,x,y,z,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hdx
  · change (p ≫ (y * (snd (X ⊗ X) X ≫ π⁻¹))).left (⊥ : PrimeSpectrum ℂ) ∈ W at hdy
    simpa only [a,b,x,y,z,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hdy
  · change (p ≫ ((fst (X ⊗ X) X ≫ a) * (snd (X ⊗ X) X ≫ π⁻¹))).left (⊥ : PrimeSpectrum ℂ) ∈ W at hdz
    simpa only [a,b,x,y,z,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv] using hdz
  · change (p ≫ ((fst (X ⊗ X) X ≫ b) * (snd (X ⊗ X) X ≫ π⁻¹))).left (⊥ : PrimeSpectrum ℂ) ∈ W at hdt
    simpa only [a,b,x,y,z,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using hdt
#print axioms complexTestTriple

end Q484.HeightFull.ActualVectorAtlas

