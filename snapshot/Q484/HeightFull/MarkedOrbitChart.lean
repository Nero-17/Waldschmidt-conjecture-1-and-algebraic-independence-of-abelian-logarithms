import Q484.HeightFull.ActionGroundChart
import Q484.HeightFull.RankArchChosenSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O

open Q484.Projection.ProjectiveChart
theorem markedOrbitChart (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K}
    (P b : BK) (hb : b ≠ 0) (hne : b ≠ -P)
    (m : ActionMilneModel (C:=C) π e (restrictPoints C.variety (fieldPointArrow K ℂ) P)) :
    ∃ v : O ⟶ vectorOpen C m.Uₐ, v ≫ vectorOpenMap C m.Uₐ = b.toMul ∧
      (v ≫ actionMilneSection m) ≫ π = b.toMul := by
  let Uₐ := m.Uₐ
  have inj := fieldPoints_injective K ℂ C.variety
  have mem := m.cover (restrictPoints C.variety (fieldPointArrow K ℂ) b)
    ((map_ne_zero_iff _ inj).mpr hb) (by
      rw [ne_eq,add_eq_zero_iff_eq_neg,← map_neg]
      exact inj.ne hne)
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
  exact ⟨v,hv,by rw [Category.assoc,rankArchChosenSection]; exact hv⟩

#print axioms markedOrbitChart
end Q484.HeightFull
