import Q484.HeightFull.ActualUUUOriginRule
import Q484.HeightFull.ActualUUUUniformTests
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "σ" => A.variety.hom
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "T" => (Over.mk (fieldSpecMap K ℂ))
variable {U V : A.variety.left.Opens}
  {i : 𝔸(Unit; U.toScheme) ⟶ E} {j : 𝔸(Unit; V.toScheme) ⟶ E}
  {uniform : ℂ →+ A.pointsOver ℂ}

open CartesianMonoidalCategory

local notation "μ₀" => (fst A.variety A.variety * snd A.variety A.variety).left
local notation "L₀" => (((pullback.fst σ σ) ⁻¹ᵁ U ⊓ (pullback.snd σ σ) ⁻¹ᵁ U ⊓ μ₀ ⁻¹ᵁ U) : (pullback σ σ).Opens)

theorem actualUUUOriginTests [Smooth π] [Smooth (π ≫ σ)]
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (chart : ∀ t : A.pointsOver ℂ, t.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U ↔ t ≠ 0)
    (hd : Dense (U : Set A.variety.left))
    (ξ yCoord : Γ(U.toScheme,⊤))
    (coord : ∀ (z : ℂ) (p : Spec (.of ℂ) ⟶ U.toScheme),
      p ≫ U.ι = (uniform z).toMul.left →
      picGeoComplexRing (p.appTop ξ) = P z ∧ 2*picGeoComplexRing (p.appTop yCoord) = Y z) :
    ∃ (f g r : (L₀).toScheme ⟶ U.toScheme),
      f ≫ U.ι = (L₀).ι ≫ pullback.fst σ σ ∧
      g ≫ U.ι = (L₀).ι ≫ pullback.snd σ σ ∧
      r ≫ U.ι = (L₀).ι ≫ μ₀ ∧
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ (L₀).toScheme)
      (c : BaseCorrection U V σ B),
      p ≫ (L₀).ι = B.ι ∧ c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
      c.value * ((p ≫ g).appTop ξ-(p ≫ f).appTop ξ) =
        (p ≫ f).appTop yCoord-(p ≫ g).appTop yCoord ∧
      ((p ≫ r) ≫ U.ι = B.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left) ∧
      (∀ u v : ℂ, S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
        ∃ w : Spec (.of ℂ) ⟶ B.toScheme,
          w ≫ B.ι = (lift (uniform u).toMul (uniform v).toMul).left) ∧
      ∀ (m : X₀ ⊗ X₀ ⟶ X₀)
    (law : ∃ z, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ B) c
        (IsOpenImmersion.lift B.ι (((pairBase π σ) ⁻¹ᵁ B).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) z ∧
        ((pairBase π σ) ⁻¹ᵁ B).ι ≫ m.left =
          homOfVector ((IsOpenImmersion.lift B.ι (((pairBase π σ) ⁻¹ᵁ B).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ p ≫ r)
          (fun _ : Unit => z) ≫ i),
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X₀ ⊗ X₀ =>
      plus m (p ≫ fst X₀ X₀) (p ≫ snd X₀ X₀) = plus m (p ≫ snd X₀ X₀) (p ≫ fst X₀ X₀)) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ (X₀ ⊗ X₀) ⊗ X₀ =>
      let x := p ≫ fst (X₀ ⊗ X₀) X₀ ≫ fst X₀ X₀
      let y := p ≫ fst (X₀ ⊗ X₀) X₀ ≫ snd X₀ X₀
      let z := p ≫ snd (X₀ ⊗ X₀) X₀
      plus m (plus m x y) z = plus m x (plus m y z)) := by
  have mem (u : ℂ) (h : S u ≠ 0) : (uniform u).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U :=
    (chart _).mpr (mt (kernel u).mpr h)
  obtain ⟨f,g,r,hf,hg,hr,B,p,c,hp,h₁,h₂,chord,out,reach,rule⟩ :=
    actualUUUOriginRule (A:=A) (uniform:=uniform) (j:=j) π hi S P Y ξ yCoord coord mem
  refine ⟨f,g,r,hf,hg,hr,B,p,c,hp,h₁,h₂,chord,out,reach,?_⟩
  intro m law
  let proj : X₀ ⟶ A.variety := Over.homMk π rfl
  haveI : Smooth proj.left := ‹Smooth π›
  haveI : Smooth (X₀).hom := ‹Smooth (π ≫ σ)›
  exact actualUUUUniformTests (A:=A) (X:=X₀) (uniform:=uniform) (i:=i) (m:=m)
    disc simple (rule m law) proj hi onto kernel (fun h => (chart 0).mp h rfl) hd

#print axioms actualUUUOriginTests
end Q484.HeightFull
