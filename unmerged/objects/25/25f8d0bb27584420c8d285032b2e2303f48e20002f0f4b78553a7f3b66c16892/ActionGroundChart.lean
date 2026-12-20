import Q484.HeightFull.SchemeFrames
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.VectorOpenPoint
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O

theorem actionGroundChart (π : T ⟶ C.variety) [IsMonHom π]
    (sections : ∀ y : C.variety.left, ∃ U : C.variety.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ T.left, s ≫ π.left = U.ι)
    (P : BK) (q : C.pointsOver ℂ) (hq : restrictPoints C.variety (fieldPointArrow K ℂ) P = q)
    (Uₐ : C.variety.left.Opens)
    (cover : ∀ a : C.pointsOver ℂ, a ≠ 0 → a + q ≠ 0 →
      a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ)
    (sT : vectorOpen C Uₐ ⟶ T) (hsT : sT ≫ π = vectorOpenMap C Uₐ) :
    ∃ secK : BK → schemePoints T O, (∀ a, markedGroundMap π (secK a) = a) ∧
      ∀ b, b ≠ 0 → b ≠ P → b ≠ -P → ∃ v : O ⟶ vectorOpen C Uₐ,
        v ≫ vectorOpenMap C Uₐ = b.toMul ∧ v ≫ sT = (secK b).toMul := by
  have pick (b : BK) : ∃ x : schemePoints T O, markedGroundMap π x = b ∧
      (b ≠ 0 → b ≠ P → b ≠ -P → ∃ v : O ⟶ vectorOpen C Uₐ,
        v ≫ vectorOpenMap C Uₐ = b.toMul ∧ v ≫ sT = x.toMul) := by
    by_cases hb : b ≠ 0 ∧ b ≠ -P
    · have inj := fieldPoints_injective K ℂ C.variety
      have mem := cover (restrictPoints C.variety (fieldPointArrow K ℂ) b)
        ((map_ne_zero_iff _ inj).mpr hb.1) (by
          rw [← hq, ne_eq,add_eq_zero_iff_eq_neg,← map_neg]
          exact inj.ne hb.2)
      change b.toMul.left ((fieldPointArrow K ℂ).left (⊥ : PrimeSpectrum ℂ)) ∈ Uₐ at mem
      have hr : Set.range b.toMul.left ⊆ Set.range Uₐ.ι := by
        rintro _ ⟨z,rfl⟩
        rw [Subsingleton.elim (α := PrimeSpectrum K) z ((fieldPointArrow K ℂ).left (⊥ : PrimeSpectrum ℂ))]
        exact ⟨⟨_,mem⟩,rfl⟩
      let w := IsOpenImmersion.lift Uₐ.ι b.toMul.left hr
      have hw : w ≫ Uₐ.ι = b.toMul.left := IsOpenImmersion.lift_fac _ _ _
      let v : O ⟶ vectorOpen C Uₐ := Over.homMk w (by
        change w ≫ Uₐ.ι ≫ C.variety.hom = _
        rw [← Category.assoc,hw]
        exact Over.w b.toMul)
      have hv : v ≫ vectorOpenMap C Uₐ = b.toMul := Over.OverMorphism.ext hw
      refine ⟨Additive.ofMul (v ≫ sT),?_,fun _ _ _ => ⟨v,hv,rfl⟩⟩
      apply Additive.toMul.injective
      change (v ≫ sT) ≫ π = b.toMul
      rw [Category.assoc,hsT,hv]
    · obtain ⟨x,hx⟩ := local_section_surjective (𝟙 (Spec (.of K))) π sections b.toMul
      exact ⟨Additive.ofMul x, Additive.toMul.injective hx,fun h _ h' => (hb ⟨h,h'⟩).elim⟩
  choose secK hsK chartK using pick
  exact ⟨secK,hsK,chartK⟩

#print axioms actionGroundChart
end Q484.HeightFull
