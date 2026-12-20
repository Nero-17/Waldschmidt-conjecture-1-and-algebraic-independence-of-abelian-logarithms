import Q484.Rank.D11Simple
import Q484.Geometry.OrbitDense
import Q484.Geometry.AbelianTopology

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski
set_option backward.isDefEq.respectTransparency false

theorem d11ClosedLiftRange {S : Scheme.{0}} {X Y Z : Over S}
    (i : X ⟶ Z) [IsClosedImmersion i.left] (g : Y ⟶ Z)
    [AlgebraicGeometry.IsReduced Y.left]
    (h : Set.range g.left ⊆ Set.range i.left) :
    ∃ j : Y ⟶ X, j ≫ i = g := by
  have hk : i.left.ker ≤ g.left.ker := by
    rw [← map_bot g.left, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro y _
    exact i.left.range_subset_ker_support (h ⟨y, rfl⟩)
  let j := IsClosedImmersion.lift i.left g.left hk
  have hj : j ≫ i.left = g.left := IsClosedImmersion.lift_fac _ _ _
  have hw : j ≫ X.hom = Y.hom := by
    rw [← Over.w i, ← Category.assoc, hj, Over.w g]
  exact ⟨Over.homMk j hw, Over.OverMorphism.ext hj⟩

theorem d11ReducedClosed {Z : Scheme.{0}} (W : Closeds Z) :
    AlgebraicGeometry.IsReduced (vanishingIdeal W).subscheme := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
    (vanishingIdeal W).subschemeCover.openCover]
  intro U
  change Z.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(Z, U.1) ⧸ (vanishingIdeal W).ideal U)))
  apply (AlgebraicGeometry.affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

local notation "Ω" => AlgebraicClosure ℚ
theorem d11_scheme (A : AbelianVariety ℚ) (W : Closeds A.variety.left) :
    ∃ (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety), IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced X.left ∧ ∀ x : A.pointsOver Ω,
        x.toMul.left (⊥ : PrimeSpectrum Ω) ∈ W ↔
          ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul := by
  let I := vanishingIdeal W
  let X := Over.mk (I.subschemeι ≫ A.variety.hom)
  let i : X ⟶ A.variety := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : Set.range i.left = (W : Set A.variety.left) := I.range_subschemeι
  refine ⟨X,i,inferInstance,d11ReducedClosed W,fun x => ?_⟩
  change x.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (W : Set A.variety.left) ↔ _
  rw [← hr]
  constructor
  · intro hx
    have : AlgebraicGeometry.IsReduced (Over.mk (fieldSpecMap ℚ Ω)).left := by
      change AlgebraicGeometry.IsReduced (Spec (.of Ω))
      exact (AlgebraicGeometry.affine_isReduced_iff _).mpr (inferInstanceAs (_root_.IsReduced Ω))
    apply d11ClosedLiftRange i x.toMul
    rintro _ ⟨p,rfl⟩
    have hp : p = (⊥ : PrimeSpectrum Ω) := @Subsingleton.elim (PrimeSpectrum Ω) inferInstance p ⊥
    rw [hp]
    exact hx
  · rintro ⟨y,hy⟩
    rw [← hy]
    exact ⟨y.left (⊥ : PrimeSpectrum Ω),rfl⟩
#print axioms d11_scheme
end Q484.Rank
