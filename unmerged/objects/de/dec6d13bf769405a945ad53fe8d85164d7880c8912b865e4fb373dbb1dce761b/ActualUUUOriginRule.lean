import Q484.HeightFull.ActualUUUSecantRule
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

theorem actualUUUOriginPair (P Q : A.pointsOver ℂ)
    (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (hs : (P + Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U) :
    ∃ w : Spec (.of ℂ) ⟶ (L₀).toScheme, w ≫ (L₀).ι = (lift P.toMul Q.toMul).left := by
  let t := (lift P.toMul Q.toMul).left
  have a : t ≫ pullback.fst σ σ = P.toMul.left :=
    congrArg CommaMorphism.left (lift_fst P.toMul Q.toMul)
  have b : t ≫ pullback.snd σ σ = Q.toMul.left :=
    congrArg CommaMorphism.left (lift_snd P.toMul Q.toMul)
  have c : t ≫ μ₀ = (P+Q).toMul.left := by
    have h : lift P.toMul Q.toMul ≫ (fst A.variety A.variety * snd A.variety A.variety) =
        P.toMul * Q.toMul := by rw [MonObj.comp_mul,lift_fst,lift_snd]
    exact congrArg CommaMorphism.left h
  have inc : Set.range t ⊆ Set.range (L₀).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    have ez : z = (⊥ : PrimeSpectrum ℂ) := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
    refine ⟨⟨?_,?_⟩,?_⟩
    · change (t ≫ pullback.fst σ σ) z ∈ U
      rwa [a,ez]
    · change (t ≫ pullback.snd σ σ) z ∈ U
      rwa [b,ez]
    · change (t ≫ μ₀) z ∈ U
      rwa [c,ez]
  exact ⟨IsOpenImmersion.lift _ t inc,IsOpenImmersion.lift_fac _ _ _⟩

theorem actualUUUOriginRule
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (S P Y : ℂ → ℂ)
    (ξ yCoord : Γ(U.toScheme,⊤))
    (coord : ∀ (z : ℂ) (p : Spec (.of ℂ) ⟶ U.toScheme),
      p ≫ U.ι = (uniform z).toMul.left →
      picGeoComplexRing (p.appTop ξ) = P z ∧ 2*picGeoComplexRing (p.appTop yCoord) = Y z)
    (mem : ∀ u, S u ≠ 0 → (uniform u).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U) :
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
          (fun _ : Unit => z) ≫ i)
    {x y : T ⟶ X₀} {u v a b : ℂ}
    (hx : readU (A:=A) (X:=X₀) U i uniform x u a)
    (hy : readU (A:=A) (X:=X₀) U i uniform y v b),
    S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
    readU (A:=A) (X:=X₀) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v) := by
  have restrict (h : pullback σ σ ⟶ A.variety.left) (le : L₀ ≤ h ⁻¹ᵁ U) :
      ∃ f : (L₀).toScheme ⟶ U.toScheme, f ≫ U.ι = (L₀).ι ≫ h := by
    have inc : Set.range ((L₀).ι ≫ h) ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩
      exact le z.property
    exact ⟨IsOpenImmersion.lift _ _ inc,IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨f,hf⟩ := restrict (pullback.fst σ σ) (inf_le_left.trans inf_le_left)
  obtain ⟨g,hg⟩ := restrict (pullback.snd σ σ) (inf_le_left.trans inf_le_right)
  obtain ⟨r,hr⟩ := restrict μ₀ inf_le_right
  refine ⟨f,g,r,hf,hg,hr,actualUUUSecantRule (A:=A) (uniform:=uniform) (j:=j) π hi f g r hf hg hr S P Y ξ yCoord coord ?_⟩
  intro u v hu hv hs
  exact actualUUUOriginPair (A:=A) (U:=U) (uniform u) (uniform v) (mem u hu) (mem v hv)
    (by rw [← map_add]; exact mem _ hs)

#print axioms actualUUUOriginPair
#print axioms actualUUUOriginRule
end Q484.HeightFull
