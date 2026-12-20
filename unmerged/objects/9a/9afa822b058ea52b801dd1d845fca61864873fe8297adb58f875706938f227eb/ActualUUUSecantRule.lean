import Q484.HeightFull.ActualUUUSecantOpen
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

theorem actualUUUSecantRule
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    {L : (pullback σ σ).Opens}
    (f g r : L.toScheme ⟶ U.toScheme)
    (hf : f ≫ U.ι = L.ι ≫ pullback.fst σ σ)
    (hg : g ≫ U.ι = L.ι ≫ pullback.snd σ σ)
    (hr : r ≫ U.ι = L.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left)
    (S P Y : ℂ → ℂ)
    (ξ yCoord : Γ(U.toScheme,⊤))
    (coord : ∀ (z : ℂ) (p : Spec (.of ℂ) ⟶ U.toScheme),
      p ≫ U.ι = (uniform z).toMul.left →
      picGeoComplexRing (p.appTop ξ) = P z ∧ 2*picGeoComplexRing (p.appTop yCoord) = Y z)
    (cover : ∀ u v : ℂ, S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 →
      ∃ w : Spec (.of ℂ) ⟶ L.toScheme,
        w ≫ L.ι = (lift (uniform u).toMul (uniform v).toMul).left) :
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection U V σ B),
      p ≫ L.ι = B.ι ∧ c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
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
  obtain ⟨B,p,c,hp,h₁,h₂,chord,mem⟩ :=
    actualUUUSecantOpen (A:=A) (V:=V) f g hf hg ξ yCoord
  have out : (p ≫ r) ≫ U.ι = B.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left := by
    rw [Category.assoc,hr,← Category.assoc,hp]
  have reach (u v : ℂ) (hu : S u ≠ 0) (hv : S v ≠ 0) (hs : S (u+v) ≠ 0) (ne : P u ≠ P v) :
      ∃ w : Spec (.of ℂ) ⟶ B.toScheme, w ≫ B.ι = (lift (uniform u).toMul (uniform v).toMul).left := by
    obtain ⟨w,hw⟩ := cover u v hu hv hs
    obtain ⟨xu,_⟩ := coord u (w ≫ f) (by
      rw [Category.assoc,hf,← Category.assoc,hw]
      exact congrArg CommaMorphism.left (lift_fst (uniform u).toMul (uniform v).toMul))
    obtain ⟨xv,_⟩ := coord v (w ≫ g) (by
      rw [Category.assoc,hg,← Category.assoc,hw]
      exact congrArg CommaMorphism.left (lift_snd (uniform u).toMul (uniform v).toMul))
    obtain ⟨t,ht⟩ := mem w (by rwa [xu,xv])
    exact ⟨t,ht.trans hw⟩
  refine ⟨B,p,c,hp,h₁,h₂,chord,out,reach,?_⟩
  intro m law x y u v a b hx hy hu hv hs ne
  obtain ⟨w,hw⟩ := reach u v hu hv hs ne
  exact actualUUUSecant π hi c h₁ h₂ (p ≫ r) out m law hx hy (map_add uniform u v)
    w hw P Y ne ξ yCoord coord chord

#print axioms actualUUUSecantRule
end Q484.HeightFull
