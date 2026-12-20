import Q484.HeightFull.ActualUUUSelect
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
variable {U V : A.variety.left.Opens}
  {i : 𝔸(Unit; U.toScheme) ⟶ E} {j : 𝔸(Unit; V.toScheme) ⟶ E}
  {uniform : ℂ → A.pointsOver ℂ}

open CartesianMonoidalCategory

theorem actualUUUSecant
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
    {x y : T ⟶ X₀} {u v a b : ℂ}
    (hx : readU (A:=A) (X:=X₀) U i uniform x u a)
    (hy : readU (A:=A) (X:=X₀) U i uniform y v b)
    (add : uniform (u+v) = uniform u + uniform v)
    (w : Spec (.of ℂ) ⟶ B.toScheme)
    (hw : w ≫ B.ι = (lift (uniform u).toMul (uniform v).toMul).left)
    (P Y : ℂ → ℂ) (ne : P u ≠ P v)
    (ξ yCoord : Γ(U.toScheme,⊤))
    (coord : ∀ (z : ℂ) (p : Spec (.of ℂ) ⟶ U.toScheme),
      p ≫ U.ι = (uniform z).toMul.left →
      picGeoComplexRing (p.appTop ξ) = P z ∧ 2*picGeoComplexRing (p.appTop yCoord) = Y z)
    (chord : c.value * (g.appTop ξ-f.appTop ξ) = f.appTop yCoord-g.appTop yCoord) :
    readU (A:=A) (X:=X₀) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v) := by
  apply actualUUUSelect π hi c hf hg r hr m law hx hy add w hw
  have h₁ := c.first_eq
  have h₂ := c.second_eq
  rw [hf,foot,Category.comp_id] at h₁
  rw [hg,foot,Category.comp_id] at h₂
  obtain ⟨xu,yu⟩ := coord u (w ≫ f) (by
    rw [Category.assoc,h₁,← Category.assoc,hw]
    exact congrArg CommaMorphism.left (lift_fst (uniform u).toMul (uniform v).toMul))
  obtain ⟨xv,yv⟩ := coord v (w ≫ g) (by
    rw [Category.assoc,h₂,← Category.assoc,hw]
    exact congrArg CommaMorphism.left (lift_snd (uniform u).toMul (uniform v).toMul))
  simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply] at xu yu xv yv
  have h := congrArg (fun z => picGeoComplexRing (w.appTop z)) chord
  simp only [map_mul,map_sub,xu,xv] at h
  rw [coverSlope,if_neg ne,← neg_div]
  apply (eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ne))).mpr
  linear_combination -2*h - yu + yv

theorem actualUUUSecantCorrection {B : (pullback σ σ).Opens}
    (f g : B.toScheme ⟶ U.toScheme)
    (hf : f ≫ U.ι = B.ι ≫ pullback.fst σ σ)
    (hg : g ≫ U.ι = B.ι ≫ pullback.snd σ σ)
    (ξ yCoord : Γ(U.toScheme,⊤)) (unit : IsUnit (g.appTop ξ-f.appTop ξ)) :
    ∃ c : BaseCorrection U V σ B, c.first = .inl f ∧ c.secondInput = .inl g ∧
      c.value * (g.appTop ξ-f.appTop ξ) = f.appTop yCoord-g.appTop yCoord := by
  obtain ⟨d,hd⟩ := unit.exists_right_inv
  refine ⟨⟨.inl f,.inl g,by rw [foot,Category.comp_id,hf],by rw [foot,Category.comp_id,hg],
      (f.appTop yCoord-g.appTop yCoord)*d⟩,rfl,rfl,?_⟩
  change (f.appTop yCoord-g.appTop yCoord)*d*(g.appTop ξ-f.appTop ξ) = _
  rw [mul_assoc,mul_comm d,hd,mul_one]

#print axioms actualUUUSecant
#print axioms actualUUUSecantCorrection
end Q484.HeightFull

