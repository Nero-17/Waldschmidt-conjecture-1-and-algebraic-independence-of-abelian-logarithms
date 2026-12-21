import Q484.Curve.SectionTwelveBoundary
import Q484.Geometry.Milne
import JTreeAbel

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

theorem sectionTwelveBoundaryOneTwoPoint (A H Y : AbelianVariety k) (f : C ⟶ A.variety)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left)
    (dim : topologicalKrullDim Y.variety.left = 1)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      stollCurvePoints C A f z.1 - stollCurvePoints C A f z.2) : Set A.points))
    {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (milne : Y.MilneFiniteFlat) (branch : ∃ y : Y.points, y ≠ 0 ∧ (2 : ℕ) • y = 0)
    (inside : ∀ v ∈ subgroupLie H A i chart,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) :
    let q := mapPoints A Y π
    let e := stollCurvePoints C A f
    Function.Surjective (q ∘ e) ∧
    (∀ x m, 0 < (m : ℕ) → m • q (e x) = 0 → x ∈ commonZeros Γ e L K) ∧
    (commonZeros Γ e L K).Infinite := by
  intro q e
  obtain ⟨fills, pointwise, conclude⟩ :=
    sectionTwelveBoundaryOne C A H Y f i π pb dim gen chart good p Γ L hn inside
  refine ⟨fills, pointwise, conclude ?_⟩
  obtain ⟨hf, hflat⟩ := milne 2 (by decide)
  haveI := Y.finite_flat_onto (Y.multiplication 2).left
  exact abel_torsion_from_division (p := 2) (by decide)
    (Y.multiplication_surjective 2) branch

end Q484.Curve
