import Mathlib
import Q484.Geometry.CompactTower
import JBTreeActual
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module
open scoped CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.AbelianVariety.ambientTopology schemePointZariski pointZariski Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

theorem sectionTwelveBoundaryOneProper (A H Y : AbelianVariety k) (f : C ⟶ A.variety)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left)
    (dim : topologicalKrullDim Y.variety.left = 1)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      stollCurvePoints C A f z.1 - stollCurvePoints C A f z.2) : Set A.points))
    {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (milne : Y.MilneFiniteFlat) [Algebra k ℂ]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NoncompactSpace W]

    (expMap : W →+ Y.pointsOver ℂ) (hc : Continuous expMap)
    (ho : IsOpenMap expMap) (hs : Function.Surjective expMap)
    (hloc : ∃ U ∈ nhds (0 : W), Set.InjOn expMap U)
    (inside : ∀ v ∈ subgroupLie H A i chart,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) :
    let q := mapPoints A Y π
    let e := stollCurvePoints C A f
    Function.Surjective (q ∘ e) ∧
    (∀ x m, 0 < (m : ℕ) → m • q (e x) = 0 → x ∈ commonZeros Γ e L K) ∧
    (commonZeros Γ e L K).Infinite := by
  letI : CompactSpace (Y.pointsOver ℂ) := proper_fieldPoints_compact Y.variety ℂ
  exact sectionTwelveBoundaryOneExp C A H Y f i π pb dim gen chart good p Γ L hn
    milne expMap hc ho hs hloc inside

end Q484.Curve
