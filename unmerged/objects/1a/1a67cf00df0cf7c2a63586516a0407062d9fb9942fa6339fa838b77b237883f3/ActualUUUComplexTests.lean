import Q484.HeightFull.ActualUUUAssocOpen
import Q484.HeightFull.ActualComplexTestAxes
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {X : Over (Spec (.of K))}
variable {U : A.variety.left.Opens} {i : 𝔸(Unit; U.toScheme) ⟶ X.left}
  {uniform : ℂ → A.pointsOver ℂ} {m : X ⊗ X ⟶ X}
  {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
  (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
  (sumRule : ∀ {x y : (Over.mk (fieldSpecMap K ℂ)) ⟶ X} {u v a b : ℂ},
    readU (A:=A) (X:=X) U i uniform x u a → readU (A:=A) (X:=X) U i uniform y v b →
    S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
    readU (A:=A) (X:=X) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v))

variable (π : X ⟶ A.variety)
  (lift : ∀ x : (Over.mk (fieldSpecMap K ℂ)) ⟶ X, (x ≫ π).left (⊥ : PrimeSpectrum ℂ) ∈ U →
    ∃ u a : ℂ, x ≫ π = (uniform u).toMul ∧ readU (A:=A) (X:=X) U i uniform x u a)
  (add : ∀ u v, (uniform (u+v)).toMul = (uniform u).toMul * (uniform v).toMul)
  (sub : ∀ u v, (uniform (u-v)).toMul = (uniform u).toMul / (uniform v).toMul)
  (nz : ∀ u, (uniform u).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → S u ≠ 0)
open CartesianMonoidalCategory
include disc simple sumRule lift add sub nz in
theorem actualUUUComplexTests [Smooth π.left] [Smooth X.hom] (hd : Dense (U : Set A.variety.left)) :
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X ⊗ X =>
      plus m (p ≫ fst X X) (p ≫ snd X X) = plus m (p ≫ snd X X) (p ≫ fst X X)) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ (X ⊗ X) ⊗ X =>
      let x := p ≫ fst (X ⊗ X) X ≫ fst X X
      let y := p ≫ fst (X ⊗ X) X ≫ snd X X
      let z := p ≫ snd (X ⊗ X) X
      plus m (plus m x y) z = plus m x (plus m y z)) := by
  constructor
  · apply complexTestPair π U hd
    intro p
    simpa only [Category.assoc] using
      actualUUUCommOpen disc simple sumRule π lift add sub nz (p ≫ fst X X) (p ≫ snd X X)
  · apply complexTestTriple π U hd
    intro p
    simpa only [Category.assoc] using
      actualUUUAssocOpen disc simple sumRule π lift add sub nz (p ≫ fst (X ⊗ X) X ≫ fst X X)
        (p ≫ fst (X ⊗ X) X ≫ snd X X) (p ≫ snd (X ⊗ X) X)

#print axioms actualUUUComplexTests
end Q484.HeightFull
