import Q484.Curve.SectionTwelveCodimensionN7
import Q484.Curve.StollPolarQuotient

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]

-- Lines 4302–4304. The polar quotient may have additional finite kernel.
theorem tree_polar_boundary_one {n : ℕ} (A H D : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (φ : A.variety ⟶ D.variety) [IsMonHom φ]
    [IsFinite (i ≫ φ).left] [Surjective (i ≫ φ).left] [Etale (i ≫ φ).left]
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K))
    (sub : (subgroupPoints H A i : Set A.points) ⊆ logPreimage Γ L K)
    (dim : n - finrank k (subgroupLie H A i chart) = 1)
    (f : C ⟶ A.variety)
    (gen : ∀ G : AddSubgroup A.points, IsClosed (G : Set A.points) →
      (∀ x y, stollCurvePoints C A f x - stollCurvePoints C A f y ∈ G) → G = ⊤) :
    ∃ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) (_ : IsMonHom π),
      finrank k (lieSpace Y.variety Y.origin) = 1 ∧
      Function.Surjective (mapPoints A Y π ∘ stollCurvePoints C A f) ∧
      ∀ x m, 0 < (m : ℕ) → m • mapPoints A Y π (stollCurvePoints C A f x) = 0 →
        x ∈ commonZeros Γ (stollCurvePoints C A f) L K := by
  obtain ⟨Y, π, mon, ft, sur, _, eq, b, hb, kill⟩ := stoll_polar_quotient A H D i φ
  letI := mon
  letI := ft
  letI := sur
  have de := stoll_exact_lie_dimension K p A H Y i π chart good eq
  have dy : finrank k (lieSpace Y.variety Y.origin) = 1 := by omega
  have low : topologicalKrullDim Y.variety.left ≤ 1 := by
    have le := Q484.Local.closedGroupDimension Y.variety Y.origin
    rw [dy] at le
    simpa using le
  refine ⟨Y, π, mon, dy, sectionTwelveFillsGeneratedN7 C A Y f π low gen, ?_⟩
  refine commonZeros_torsion Γ (stollCurvePoints C A f) (mapPoints A Y π) L ?_
  intro a ha
  have hm : L (b • a) ∈ Submodule.span K (L '' (Γ : Set A.points)) :=
    sub (kill a (AddMonoidHom.mem_ker.mpr ha))
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul K] at hm
  have hs := (Submodule.span K (L '' (Γ : Set A.points))).smul_mem (b : K)⁻¹ hm
  rw [inv_smul_smul₀ (Int.cast_ne_zero.mpr hb)] at hs
  exact hs

end Q484.Curve
