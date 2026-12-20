import Q484.HeightFull.ActualPolarLawGeoOdd
import Q484.HeightFull.ActualOriginCoordinateTransition
import Q484.HeightFull.ActualOriginCoordinateStable
import Q484.HeightFull.ActualOriginCoordinateOdd
import Q484.HeightFull.ActualPolarLawAffine
import Q484.HeightFull.DescendDense
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)


set_option quotPrecheck false
local notation "A₁" => (e ⁻¹ᵁ U K 2)
local notation "V₁" => actionPolarOpen e b
local notation "I₁" => (A₁ ⊓ V₁ : C.variety.left.Opens)
local notation "N₁" => ((𝟙 C.variety)⁻¹).left
include rep in
theorem actualAtlasNeg (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (d : Γ((I₁).toScheme,⊤))
    (hd : d * (C.variety.left.homOfLE (show I₁ ≤ V₁ from inf_le_right)).appTop
      (actionPolarParam e b) = 1) :
    ∃ (nu : (A₁).toScheme ⟶ (A₁).toScheme) (nv : (V₁).toScheme ⟶ (V₁).toScheme)
      (ni : (I₁).toScheme ⟶ (I₁).toScheme),
      nu ≫ (A₁).ι = (A₁).ι ≫ N₁ ∧ nv ≫ (V₁).ι = (V₁).ι ≫ N₁ ∧
      ni ≫ (I₁).ι = (I₁).ι ≫ N₁ ∧ N₁ ≫ N₁ = 𝟙 C.variety.left ∧ ni.appTop d = -d := by
  have odd := actualPolarLawGeoOdd e u rep
  have neg (y : C.pointsOver ℂ) : y.toMul ≫ (𝟙 C.variety)⁻¹ = (-y).toMul := by
    have h := map_neg (restrictPoints C.variety y.toMul) (Additive.ofMul (𝟙 C.variety))
    change Additive.ofMul (y.toMul ≫ (𝟙 C.variety)⁻¹) = Additive.ofMul (y.toMul ≫ 𝟙 C.variety)⁻¹ at h
    rw [Category.comp_id] at h
    exact Additive.ofMul.injective h
  have stable (W : C.variety.left.Opens)
      (h : ∀ y : C.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W →
        (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W) : W ≤ N₁ ⁻¹ᵁ W := by
    apply vectorOpenComplexLE C
    intro y hy
    have t := h y hy
    rw [← neg y] at t
    exact t
  have a : A₁ ≤ N₁ ⁻¹ᵁ A₁ := by
    apply stable
    intro y hy
    by_cases hz : y = 0
    · simpa only [hz,neg_zero] using hy
    · exact (actualPolarLawGeoAffine e u rep (-y) (neg_ne_zero.mpr hz)).choose
  have v : V₁ ≤ N₁ ⁻¹ᵁ V₁ := (actualPolarStable e odd b).symm.le
  have make (W : C.variety.left.Opens) (h : W ≤ N₁ ⁻¹ᵁ W) :
      ∃ m : W.toScheme ⟶ W.toScheme, m ≫ W.ι = W.ι ≫ N₁ := by
    have hr : Set.range (W.ι ≫ N₁) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      exact h x.property
    exact ⟨IsOpenImmersion.lift W.ι _ hr,IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨nu,hu⟩ := make _ a
  obtain ⟨nv,hv⟩ := make _ v
  obtain ⟨ni,hi⟩ := make (I₁) (fun _ hx => ⟨a hx.1,v hx.2⟩)
  obtain ⟨n,hn⟩ := make (e ⁻¹ᵁ U K 1) (stable _ (fun y hy => (odd y hy).choose))
  refine ⟨nu,nv,ni,hu,hv,hi,?_,(actualOriginTransitionOdd e odd b he n hn nv hv ni hi
    _ (Scheme.homOfLE_ι _ inf_le_right) d hd).2⟩
  have hh := map_neg (restrictPoints C.variety ((𝟙 C.variety)⁻¹)) (Additive.ofMul (𝟙 C.variety))
  change Additive.ofMul ((𝟙 C.variety)⁻¹ ≫ (𝟙 C.variety)⁻¹) =
    Additive.ofMul ((𝟙 C.variety)⁻¹ ≫ 𝟙 C.variety)⁻¹ at hh
  rw [Category.comp_id,inv_inv] at hh
  exact congrArg (fun f => f.left) (Additive.ofMul.injective hh)
#print axioms actualAtlasNeg
end Q484.HeightFull
