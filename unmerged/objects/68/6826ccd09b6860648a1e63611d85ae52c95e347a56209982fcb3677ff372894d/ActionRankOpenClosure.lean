import Q484.HeightFull.GoodOpenCoherence
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency false

theorem actionRankOpenOfPreimmersion {X Y : Scheme} (f : X ⟶ Y) [IsPreimmersion f]
    (U : X.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = U := by
  obtain ⟨V,hV,e⟩ := (IsPreimmersion.isEmbedding f).isInducing.isOpen_iff.mp U.isOpen
  exact ⟨⟨V,hV⟩, SetLike.coe_injective e⟩

variable {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (Y : Over (Spec (.of R)))

theorem actionRankGenericPreimmersion :
    IsPreimmersion (pullback.fst Y.hom (goodOpenSpec R K)) := by
  haveI : IsPreimmersion (goodOpenSpec R K) := IsPreimmersion.of_isLocalization R⁰
  infer_instance

theorem actionRankOpenClosure (U : (pullback Y.hom (goodOpenSpec R K)).Opens) :
    ∃ V : Y.left.Opens, (pullback.fst Y.hom (goodOpenSpec R K)) ⁻¹ᵁ V = U := by
  haveI := actionRankGenericPreimmersion K Y
  exact actionRankOpenOfPreimmersion _ U

end Q484.HeightFull
