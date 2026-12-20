import Q484.HeightFull.ActualUUUFromBase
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
  {uniform : ℂ → A.pointsOver ℂ}

open CartesianMonoidalCategory

theorem actualUUUSelect
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    {B : (pullback σ σ).Opens} (c : BaseCorrection U V σ B)
    {f g : B.toScheme ⟶ U.toScheme} (hf : c.first = .inl f) (hg : c.secondInput = .inl g)
    (r : B.toScheme ⟶ U.toScheme)
    (hr : r ≫ U.ι = B.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left)
    (m : X₀ ⊗ X₀ ⟶ X₀)
    (law : ∃ z, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ B) c
        (IsOpenImmersion.lift B.ι (((pairBase π σ) ⁻¹ᵁ B).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) z ∧
        ((pairBase π σ) ⁻¹ᵁ B).ι ≫ m.left =
          homOfVector ((IsOpenImmersion.lift B.ι (((pairBase π σ) ⁻¹ᵁ B).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ r)
          (fun _ : Unit => z) ≫ i)
    {x y : T ⟶ X₀} {u v a b s : ℂ}
    (hx : readU (A:=A) (X:=X₀) U i uniform x u a)
    (hy : readU (A:=A) (X:=X₀) U i uniform y v b)
    (add : uniform (u+v) = uniform u + uniform v)
    (w : Spec (.of ℂ) ⟶ B.toScheme)
    (hw : w ≫ B.ι = (lift (uniform u).toMul (uniform v).toMul).left)
    (hs : picGeoComplexRing (w.appTop c.value) = -s) :
    readU (A:=A) (X:=X₀) U i uniform (plus m x y) (u+v) (a+b-s) := by
  let L := (pairBase π σ) ⁻¹ᵁ B
  let l := IsOpenImmersion.lift B.ι (L.ι ≫ pairBase π σ)
    (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
  have hl : l ≫ B.ι = L.ι ≫ pairBase π σ := IsOpenImmersion.lift_fac _ _ _
  have base {x : T ⟶ X₀} {u a : ℂ} (h : readU (A:=A) (X:=X₀) U i uniform x u a) :
      x.left ≫ π = (uniform u).toMul.left := by
    obtain ⟨p,hp,hx⟩ := h
    rw [← hx,Category.assoc,← hi.w,← Category.assoc,homOfVector_over,hp]
  have pair : (lift x y).left ≫ pairBase π σ = w ≫ B.ι := by
    rw [hw]
    apply pullback.hom_ext
    · rw [Category.assoc,pairBase,pullback.lift_fst,← Category.assoc]
      rw [show (lift x y).left ≫ pullback.fst (π ≫ σ) (π ≫ σ) = x.left from
        congrArg CommaMorphism.left (lift_fst x y),base hx]
      exact (congrArg CommaMorphism.left (lift_fst (uniform u).toMul (uniform v).toMul)).symm
    · rw [Category.assoc,pairBase,pullback.lift_snd,← Category.assoc]
      rw [show (lift x y).left ≫ pullback.snd (π ≫ σ) (π ≫ σ) = y.left from
        congrArg CommaMorphism.left (lift_snd x y),base hy]
      exact (congrArg CommaMorphism.left (lift_snd (uniform u).toMul (uniform v).toMul)).symm
  have incl : Set.range (lift x y).left ⊆ Set.range L.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    change ((lift x y).left ≫ pairBase π σ) z ∈ B
    rw [pair]
    exact (w z).property
  let t := IsOpenImmersion.lift L.ι (lift x y).left incl
  have ht : t ≫ L.ι = (lift x y).left := IsOpenImmersion.lift_fac _ _ _
  have tw : t ≫ l = w := by
    apply (cancel_mono B.ι).mp
    rw [Category.assoc,hl,← Category.assoc,ht,pair]
  refine actualUUUFromBase π hi c hf hg r l hl m law hx hy t ht ?_ ?_
  · rw [← Category.assoc t,tw,Category.assoc,hr,← Category.assoc,hw,add]
    have H : lift (uniform u).toMul (uniform v).toMul ≫
        (fst A.variety A.variety * snd A.variety A.variety) =
        (uniform u).toMul * (uniform v).toMul := by
      rw [MonObj.comp_mul,lift_fst,lift_snd]
    exact congrArg CommaMorphism.left H
  · rw [tw,hs]

#print axioms actualUUUSelect
end Q484.HeightFull

