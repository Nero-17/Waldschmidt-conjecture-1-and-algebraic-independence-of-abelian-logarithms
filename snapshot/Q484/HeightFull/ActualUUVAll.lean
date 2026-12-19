import Q484.HeightFull.ActualUUVBaseZero
open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ]
local notation "C₀" => (Over.mk (fieldSpecMap K ℂ))

theorem inverseUUVAll {A : Over (Spec (.of K))} [GrpObj A]
    (U V : A.left.Opens)
    (L B : (A ⊗ A).left.Opens)
    (hl : ((fst A A).left ⁻¹ᵁ U) ⊓ ((snd A A).left ⁻¹ᵁ U) ⊓
      ((fst A A * snd A A).left ⁻¹ᵁ V) ≤ L)
    (h : L.toScheme ⟶ V.toScheme) (hh : h ≫ V.ι = L.ι ≫ (fst A A * snd A A).left)
    (o : (C₀).left ⟶ V.toScheme) (origin : o ≫ V.ι = (1 : C₀ ⟶ A).left)
    (s : Γ(V.toScheme,⊤)) (hs : o.appTop s = 0)
    (D : Γ(L.toScheme,⊤)) (unit : ∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ (h.appTop s) = 0 → φ D = 1)
    (basic : ∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ B)
    (y : C₀ ⟶ A ⊗ A)
    (hf : (y ≫ fst A A).left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (hg : (y ≫ snd A A).left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (inv : (y ≫ fst A A) * (y ≫ snd A A) = 1) :
    y.left (⊥ : PrimeSpectrum ℂ) ∈ B := by
  have ek : y.left ≫ (fst A A * snd A A).left = o ≫ V.ι := by
    rw [origin]
    exact congrArg (fun w => w.left) (show y ≫ (fst A A * snd A A) = 1 by
      rw [MonObj.comp_mul,inv])
  have ha : Set.range y.left ⊆ Set.range L.ι := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum ℂ) t ⊥]
    refine ⟨⟨_,hl ⟨⟨hf,hg⟩,?_⟩⟩,rfl⟩
    change (y.left ≫ (fst A A * snd A A).left) (⊥ : PrimeSpectrum ℂ) ∈ V
    rw [ek]
    exact (o (⊥ : PrimeSpectrum ℂ)).property
  let w := IsOpenImmersion.lift L.ι y.left ha
  have hw : w ≫ L.ι = y.left := IsOpenImmersion.lift_fac _ _ _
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
    apply unit (E.toRingHom.comp w.appTop.hom)
    change E (w.appTop (h.appTop s)) = 0
    rw [hz,map_zero]
  rw [← hw]
  apply basic
  change (⊥ : PrimeSpectrum ℂ) ∈ w ⁻¹ᵁ (L.toScheme.basicOpen D)
  erw [Scheme.preimage_basicOpen_top,hu,Scheme.basicOpen_one]
  exact Set.mem_univ _
#print axioms inverseUUVAll
end Q484.HeightFull.ActualVectorAtlas
