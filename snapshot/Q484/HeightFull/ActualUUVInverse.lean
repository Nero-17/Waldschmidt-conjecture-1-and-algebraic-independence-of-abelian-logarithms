import Q484.HeightFull.ActualAffineCoordinateTest
import Q484.HeightFull.ActualVectorAtlasGroupInvCover
import Q484.HeightFull.ActualUUVBaseZero

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [Algebra K ℂ]
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)
local notation "T₀" => Spec (.of ℂ)

theorem actualUUVInverseTest {X S : D₀} [LocallyOfFiniteType X.hom]
    (π : X ⟶ S) [Smooth π.left] (U V : S.left.Opens)
    (dense : Dense (U : Set S.left))
    (i : 𝔸(Unit; U.toScheme) ⟶ X.left) (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
    (n : X ⟶ X) (nu : U.toScheme ⟶ U.toScheme)
    (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X)
    (o : T₀ ⟶ V.toScheme)
    (unitMap : (toUnit C₀ ≫ e).left = homOfVector o (fun _ : Unit => 0) ≫ j)
    (p : (π.left ⁻¹ᵁ U).toScheme ⟶ U.toScheme)
    (z : Γ((π.left ⁻¹ᵁ U).toScheme,⊤))
    (readU : ∀ {T : Scheme.{0}} (a : T ⟶ (π.left ⁻¹ᵁ U).toScheme),
      homOfVector (a ≫ p) (fun _ : Unit => a.appTop z) ≫ i = a ≫ (π.left ⁻¹ᵁ U).ι)
    (negU : (π.left ⁻¹ᵁ U).ι ≫ n.left = homOfVector (p ≫ nu) (fun _ : Unit => -z) ≫ i)
    (addUUV : ∀ (x y : C₀ ⟶ X) (f : T₀ ⟶ U.toScheme) (u v : Γ(T₀,⊤)),
      homOfVector f (fun _ : Unit => u) ≫ i = x.left →
      homOfVector (f ≫ nu) (fun _ : Unit => v) ≫ i = y.left →
      (plus m x y).left = homOfVector o (fun _ : Unit => u + v) ≫ j) :
    ComplexTest (fun x : C₀ ⟶ X => plus m x (x ≫ n) = toUnit C₀ ≫ e) := by
  apply complexTestSmooth π _ U dense
  intro x hx
  let B := π.left ⁻¹ᵁ U
  have hr : Set.range x.left ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    have ht : (t : PrimeSpectrum ℂ) = (⊥ : PrimeSpectrum ℂ) :=
      @Subsingleton.elim (PrimeSpectrum ℂ) _ t (⊥ : PrimeSpectrum ℂ)
    rw [ht]
    exact hx
  let a := IsOpenImmersion.lift B.ι x.left hr
  have ha : a ≫ B.ι = x.left := IsOpenImmersion.lift_fac _ _ _
  have first := (readU a).trans ha
  have second : homOfVector ((a ≫ p) ≫ nu) (fun _ : Unit => -(a.appTop z)) ≫ i =
      (x ≫ n).left := by
    change _ = x.left ≫ n.left
    rw [← ha,Category.assoc a B.ι]
    change _ = a ≫ (π.left ⁻¹ᵁ U).ι ≫ n.left
    rw [negU,← Category.assoc,pullCoord]
    simp only [Category.assoc,map_neg]
  apply Over.OverMorphism.ext
  rw [addUUV x (x ≫ n) (a ≫ p) _ _ first second,add_neg_cancel,unitMap]

#print axioms actualUUVInverseTest
end
end Q484.HeightFull.ActualVectorAtlas
