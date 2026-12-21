import JKCorpet
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology MvPolynomial
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    (L : Type) [NontriviallyNormedField L] [Algebra K L]
    (f : A.variety.left ⟶ space I K)
variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] [IsClosedImmersion f]

theorem affine_polynomial_bound (B : ℝ) (q : MvPolynomial I K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : I → L, (∀ i, ‖x i‖ ≤ B) → ‖aeval x q‖ ≤ C := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖algebraMap K L a‖, norm_nonneg _, ?_⟩
    intro x _
    simp
  | add a b ha hb =>
    obtain ⟨u, hu, ha⟩ := ha
    obtain ⟨v, hv, hb⟩ := hb
    refine ⟨u + v, add_nonneg hu hv, ?_⟩
    intro x hx
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))
  | mul_X a i ha =>
    obtain ⟨u, hu, ha⟩ := ha
    refine ⟨u * max B 0, mul_nonneg hu (le_max_right _ _), ?_⟩
    intro x hx
    rw [map_mul, aeval_X, norm_mul]
    exact mul_le_mul (ha x hx) ((hx i).trans (le_max_left _ _)) (norm_nonneg _) hu

theorem torsion_section_polynomial_bound (reduction : corpetReduction)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom) (q : MvPolynomial I K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : A.pointsOver L in 𝓝 0, ∀ (P : A.pointsOver L) (n : ℕ),
      0 < n → n • P = 0 → ∀ i : I, inChart (P.toMul.left ≫ f) i →
      ∃ hi : inChart ((P+Y).toMul.left ≫ f) i,
      ∀ z, Normalized ((P+Y).toMul.left ≫ f) z →
      ‖aeval (fun k => affineCoord ((P+Y).toMul.left ≫ f) i hi k) q‖ ≤ C := by
  obtain ⟨B, _, hnear⟩ := uniform_affine_bound_of_corpetReduction L f p reduction dense M hf
  obtain ⟨C, hc, hq⟩ := affine_polynomial_bound L B q
  refine ⟨C, hc, ?_⟩
  filter_upwards [hnear] with Y hY
  intro P n hn ht i hi
  obtain ⟨hy, hz⟩ := hY P n hn ht i hi
  exact ⟨hy, fun z h => hq _ (hz z h)⟩

end
end Q484.Main
