import Q484.HeightFull.ActualUUUComplexTests
import Q484.HeightFull.ActualUUUAdd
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
  {uniform : ℂ →+ A.pointsOver ℂ} {m : X ⊗ X ⟶ X}
  {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
  (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
  (sumRule : ∀ {x y : (Over.mk (fieldSpecMap K ℂ)) ⟶ X} {u v a b : ℂ},
    readU (A:=A) (X:=X) U i uniform x u a → readU (A:=A) (X:=X) U i uniform y v b →
    S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
    readU (A:=A) (X:=X) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v))

variable (π : X ⟶ A.variety)
open CartesianMonoidalCategory
include disc simple sumRule in
theorem actualUUUUniformTests [Smooth π.left] [Smooth X.hom]
    (sq : CategoryTheory.Limits.IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π.left)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (away : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ U)
    (hd : Dense (U : Set A.variety.left)) :
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X ⊗ X =>
      plus m (p ≫ fst X X) (p ≫ snd X X) = plus m (p ≫ snd X X) (p ≫ fst X X)) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ (X ⊗ X) ⊗ X =>
      let x := p ≫ fst (X ⊗ X) X ≫ fst X X
      let y := p ≫ fst (X ⊗ X) X ≫ snd X X
      let z := p ≫ snd (X ⊗ X) X
      plus m (plus m x y) z = plus m x (plus m y z)) := by
  refine actualUUUComplexTests (uniform := ⇑uniform) disc simple sumRule π ?_ ?_ ?_ ?_ hd
  · intro x hx
    obtain ⟨u,hu⟩ := onto (Additive.ofMul (x ≫ π))
    have he : x ≫ π = (uniform u).toMul := congrArg Additive.toMul hu.symm
    rw [he] at hx
    obtain ⟨a,ha⟩ := actualUUUExistsMem (A:=A) (uniform:=⇑uniform) π sq hx he
    exact ⟨u,a,he,ha⟩
  · intro u v
    exact congrArg Additive.toMul (map_add uniform u v)
  · intro u v
    exact congrArg Additive.toMul (map_sub uniform u v)
  · intro u h hz
    rw [(kernel u).mp hz] at h
    exact away h

#print axioms actualUUUUniformTests
end Q484.HeightFull
