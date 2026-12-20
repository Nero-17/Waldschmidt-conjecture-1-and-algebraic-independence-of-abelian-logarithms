import Q484.HeightFull.ActualUVUUnit
import Q484.HeightFull.ActualAffineCoordinateTest

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [Algebra K ℂ]
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

theorem unitVUUPatch {X : D₀} [LocallyOfFiniteType X.hom]
    {S : Scheme.{0}} {U V : S.Opens}
    (π : X.left ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X)
    (o : (C₀).left ⟶ V.toScheme) (s : Γ(V.toScheme,⊤))
    (hs : o.appTop s = 0)
    (ho : o ≫ V.ι = (toUnit C₀ ≫ e).left ≫ π)
    (he : homOfVector o (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left)
    (B : (X ⊗ X).left.Opens)
    (hd : Dense (((lift (toUnit X ≫ e) (𝟙 X)).left ⁻¹ᵁ B : X.left.Opens) : Set X.left))
    (c : Correction U V π (fst X X).left (snd X X).left B)
    (a : B.toScheme ⟶ V.toScheme) (b : B.toScheme ⟶ U.toScheme)
    (ha : c.first = .inr a) (hb : c.secondInput = .inl b)
    (hz : ∃ t, c.value = a.appTop s*t)
    (z : Γ(B.toScheme,⊤)) (hc : Computes i j c z)
    (hadd : B.ι ≫ m.left = homOfVector b (fun _ : Unit => z) ≫ i) :
    ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p) := by
  let F := lift (toUnit X ≫ e) (𝟙 X)
  let W := F.left ⁻¹ᵁ B
  apply unitVUU π i j hj e m (fun p => p.left (⊥ : PrimeSpectrum ℂ) ∈ W)
  · exact complexTestOpen _ W hd (fun _ h => h)
  intro p hp
  have eq : p ≫ F = lift (toUnit C₀ ≫ e) p := by
    have ht : p ≫ toUnit X = toUnit C₀ := Subsingleton.elim _ _
    apply CartesianMonoidalCategory.hom_ext
    · simp only [F,Category.assoc,lift_fst,← Category.assoc p (toUnit X),ht]
    · simp [F]
  have range : Set.range (p ≫ F).left ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    have hx : x = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim (show PrimeSpectrum ℂ from x) (⊥ : PrimeSpectrum ℂ)
    rw [hx]
    exact hp
  let r := IsOpenImmersion.lift B.ι (p ≫ F).left range
  have hr : r ≫ B.ι = (p ≫ F).left := IsOpenImmersion.lift_fac _ _ _
  have hf : r ≫ B.ι ≫ (fst X X).left = (toUnit C₀ ≫ e).left := by
    rw [← Category.assoc,hr,eq]
    exact congrArg (fun f => f.left) (lift_fst (toUnit C₀ ≫ e) p)
  have hg : r ≫ B.ι ≫ (snd X X).left = p.left := by
    rw [← Category.assoc,hr,eq]
    exact congrArg (fun f => f.left) (lift_snd (toUnit C₀ ≫ e) p)
  have hro : r ≫ a = o := by
    apply (cancel_mono V.ι).mp
    have h := c.first_eq
    rw [ha] at h
    change a ≫ V.ι = _ at h
    rw [Category.assoc,h,← Category.assoc,Category.assoc r B.ι,hf,ho]
  refine unitVUURead i j c z hc a b ha hb (a.appTop s) hz r ?_ _ _ _ hf hg ?_ ?_
  · have h := congrArg (fun f => f.appTop s) hro
    exact h.trans hs
  · rw [hro]; exact he
  · rw [← hadd,← Category.assoc,hr,eq]; rfl
#print axioms unitVUUPatch
end
end Q484.HeightFull.ActualVectorAtlas
