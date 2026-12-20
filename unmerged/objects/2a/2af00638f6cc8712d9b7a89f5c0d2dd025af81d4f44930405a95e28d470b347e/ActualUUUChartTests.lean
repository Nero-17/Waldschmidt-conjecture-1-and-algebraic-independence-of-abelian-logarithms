import Q484.HeightFull.ActualUUUOriginTests
import Q484.HeightFull.ActualUUURead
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
open Q484.AddSection Q484.Height.MarkedProjection Q484.AddChange Q484.Projection.ProjectiveChart Q484.Main Q484.Curve Q484.AddGraph Q484.Local
variable (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (k : Fin 3) (hk : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) k),
        ∀ j, P.val j = P.val k * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) k hk j)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
include rep in
theorem actualUUUChartIff (y : A.pointsOver ℂ) :
    y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₀ ↔ y ≠ 0 := by
  constructor
  · intro hy h
    obtain ⟨x,v,hv,eq,_,_⟩ := actualUUURead e u rep (𝟙 (O₀).toScheme)
      (vectorOpenPoint A O₀ y hy).left y (by
        rw [Category.id_comp]
        exact congrArg CommaMorphism.left (vectorOpenPoint_fac A O₀ y hy))
    rw [h,map_zero] at eq
    cases eq
  · intro h
    obtain ⟨P,hP,k,hk,coords⟩ := rep y
    apply (affineCoord_ne (y.toMul.left ≫ e) k hk 2).mp
    intro hz
    have zero : P.val 2 = 0 := by rw [coords 2,hz,mul_zero]
    have he : tripleToAffine W P = 0 :=
      WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero zero
    exact h (u.injective (hP.symm.trans (he.trans (map_zero u).symm)))

variable {uniform : ℂ →+ A.pointsOver ℂ}
include rep in
theorem actualUUUChartCoord {S P Y : ℂ → ℂ}
    (kernel : ∀ z, S z = 0 ↔ uniform z = 0)
    (aff : ∀ z, S z ≠ 0 → ∃ h, u (uniform z) = .some (P z) (Y z/2) h)
    (z : ℂ) (p : Spec (.of ℂ) ⟶ (O₀).toScheme)
    (hp : p ≫ (O₀).ι = (uniform z).toMul.left) :
    picGeoComplexRing (p.appTop (actualAffinePivotRatio e 0)) = P z ∧
    2*picGeoComplexRing (p.appTop (actualAffinePivotRatio e 1)) = Y z := by
  have hn : S z ≠ 0 := mt (kernel z).mp ((actualUUUChartIff e u rep _).mp (by
    rw [← hp]
    exact (p (⊥ : PrimeSpectrum ℂ)).property))
  obtain ⟨x,y,h,eq,hx,hy⟩ := actualUUURead e u rep (𝟙 (O₀).toScheme) p (uniform z)
    (by rwa [Category.id_comp])
  obtain ⟨_,ha⟩ := aff z hn
  have same := eq.symm.trans ha
  injection same with ex ey
  rw [Scheme.Hom.id_appTop] at hx hy
  change picGeoComplexRing (p.appTop (actualAffinePivotRatio e 0)) = x at hx
  change picGeoComplexRing (p.appTop (actualAffinePivotRatio e 1)) = y at hy
  rw [hx,hy,ex,ey]
  exact ⟨rfl,by ring⟩

variable {V : A.variety.left.Opens}
  {i : 𝔸(Unit; (O₀).toScheme) ⟶ E} {j : 𝔸(Unit; V.toScheme) ⟶ E}
open CartesianMonoidalCategory
local notation "μ₀" => (fst A.variety A.variety * snd A.variety A.variety).left
local notation "L₀" => (((pullback.fst σ σ) ⁻¹ᵁ (O₀) ⊓ (pullback.snd σ σ) ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)

include rep in
theorem actualUUUChartTests [Smooth π] [Smooth (π ≫ σ)]
    (hi : IsPullback (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme) i (O₀).ι π)
    {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (hd : Dense (O₀ : Set A.variety.left))
    (aff : ∀ z, S z ≠ 0 → ∃ h, u (uniform z) = .some (P z) (Y z/2) h) :
    ∃ (f g r : (L₀).toScheme ⟶ (O₀).toScheme),
      f ≫ (O₀).ι = (L₀).ι ≫ pullback.fst σ σ ∧
      g ≫ (O₀).ι = (L₀).ι ≫ pullback.snd σ σ ∧
      r ≫ (O₀).ι = (L₀).ι ≫ μ₀ ∧
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ (L₀).toScheme)
      (c : BaseCorrection (O₀) V σ B),
      p ≫ (L₀).ι = B.ι ∧ c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
      c.value * ((p ≫ g).appTop (actualAffinePivotRatio e 0)-(p ≫ f).appTop (actualAffinePivotRatio e 0)) =
        (p ≫ f).appTop (actualAffinePivotRatio e 1)-(p ≫ g).appTop (actualAffinePivotRatio e 1) ∧
      ((p ≫ r) ≫ (O₀).ι = B.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left) ∧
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
  exact actualUUUOriginTests (A:=A) (uniform:=uniform) (j:=j) π hi disc simple onto kernel
    (actualUUUChartIff e u rep) hd (actualAffinePivotRatio e 0) (actualAffinePivotRatio e 1)
    (actualUUUChartCoord e u rep kernel aff)

#print axioms actualUUUChartIff
#print axioms actualUUUChartCoord
#print axioms actualUUUChartTests
end Q484.HeightFull
