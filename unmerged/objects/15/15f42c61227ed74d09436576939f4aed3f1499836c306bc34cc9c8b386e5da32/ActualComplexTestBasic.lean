import Q484.HeightFull.ActualComplexTestInverse
open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ]
local notation "C₀" => (Over.mk (fieldSpecMap K ℂ))
theorem inverseUUVBasicDense {X A : Over (Spec (.of K))} [GrpObj A]
    (π : X ⟶ A) [Smooth π.left] [LocallyOfFiniteType X.hom]
    (U V : A.left.Opens) (hd : Dense (U : Set A.left))
    (neg : ∀ y : C₀ ⟶ A, y.left (⊥ : PrimeSpectrum ℂ) ∈ U → (y⁻¹).left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (n : X ⟶ X) (inv : n ≫ π = π⁻¹)
    {M : Scheme.{0}} (j : (X ⊗ X).left ⟶ M) (f g k : M ⟶ A.left)
    (hf : j ≫ f = (fst X X ≫ π).left) (hg : j ≫ g = (snd X X ≫ π).left)
    (hk : j ≫ k = ((fst X X ≫ π) * (snd X X ≫ π)).left)
    (L B : M.Opens) (hl : (f ⁻¹ᵁ U) ⊓ (g ⁻¹ᵁ U) ⊓ (k ⁻¹ᵁ V) ≤ L)
    (h : L.toScheme ⟶ V.toScheme) (hh : h ≫ V.ι = L.ι ≫ k)
    (o : (C₀).left ⟶ V.toScheme) (origin : o ≫ V.ι = (1 : C₀ ⟶ A).left)
    (s : Γ(V.toScheme,⊤)) (hs : o.appTop s = 0)
    (D : Γ(L.toScheme,⊤)) (unit : ∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ (h.appTop s) = 0 → φ D = 1)
    (basic : ∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ B) :
    Dense (((lift (𝟙 X) n).left ⁻¹ᵁ (j ⁻¹ᵁ B) : X.left.Opens) : Set X.left) := by
  apply inverseUUVDense π U hd n
  intro x hx
  let r := lift x (x ≫ n)
  let a := r.left ≫ j
  have ef : a ≫ f = (x ≫ π).left := by
    unfold a
    rw [Category.assoc,hf]
    exact congrArg (fun w => w.left) (show r ≫ fst X X ≫ π = x ≫ π by simp [r])
  have eg : a ≫ g = ((x ≫ π)⁻¹).left := by
    unfold a
    rw [Category.assoc,hg]
    exact congrArg (fun w => w.left) (show r ≫ snd X X ≫ π = (x ≫ π)⁻¹ by
      rw [← Category.assoc,show r ≫ snd X X = x ≫ n by simp [r],Category.assoc,inv,GrpObj.comp_inv])
  have ek : a ≫ k = o ≫ V.ι := by
    unfold a
    rw [Category.assoc,hk,origin]
    exact congrArg (fun w => w.left) (show r ≫ ((fst X X ≫ π) * (snd X X ≫ π)) = 1 by
      rw [MonObj.comp_mul,← Category.assoc,← Category.assoc r,show r ≫ fst X X = x by simp [r],
        show r ≫ snd X X = x ≫ n by simp [r],Category.assoc,inv,GrpObj.comp_inv,mul_inv_cancel])
  have ha : Set.range a ⊆ Set.range L.ι := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum ℂ) t ⊥]
    refine ⟨⟨_,hl ⟨⟨?_,?_⟩,?_⟩⟩,rfl⟩
    · change (a ≫ f) (⊥ : PrimeSpectrum ℂ) ∈ U
      rwa [ef]
    · change (a ≫ g) (⊥ : PrimeSpectrum ℂ) ∈ U
      rw [eg]
      exact neg _ hx
    · change (a ≫ k) (⊥ : PrimeSpectrum ℂ) ∈ V
      rw [ek]
      exact (o (⊥ : PrimeSpectrum ℂ)).property
  let w := IsOpenImmersion.lift L.ι a ha
  have hw : w ≫ L.ι = a := IsOpenImmersion.lift_fac _ _ _
  have ew : w ≫ h = o := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,hh,← Category.assoc,hw,ek]
  have hz : w.appTop (h.appTop s) = 0 := by
    change (w ≫ h).appTop s = 0
    rwa [ew]
  have hu : w.appTop D = 1 := by
    let E := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
    apply E.injective
    rw [map_one]
    exact unit (E.toRingHom.comp w.appTop.hom) (by change E (w.appTop (h.appTop s)) = 0; rw [hz,map_zero])
  change a (⊥ : PrimeSpectrum ℂ) ∈ B
  rw [← hw]
  apply basic
  change (⊥ : PrimeSpectrum ℂ) ∈ w ⁻¹ᵁ (L.toScheme.basicOpen D)
  erw [Scheme.preimage_basicOpen_top,hu,Scheme.basicOpen_one]
  exact Set.mem_univ _
#print axioms inverseUUVBasicDense
end Q484.HeightFull.ActualVectorAtlas

