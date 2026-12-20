import JLNRankCorpet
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

theorem uniform_trivialization_polynomial_bound (reduction : corpetReduction)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom)
    {J : Type} [Fintype J] (q : I → J → MvPolynomial I K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ Y : A.pointsOver L in 𝓝 0, ∀ (P : A.pointsOver L) (n : ℕ),
      0 < n → n • P = 0 → ∀ i : I, inChart (P.toMul.left ≫ f) i →
      ∃ hi : inChart ((P+Y).toMul.left ≫ f) i,
      ∀ z, Normalized ((P+Y).toMul.left ≫ f) z → ∀ j : J,
      ‖aeval (fun k => affineCoord ((P+Y).toMul.left ≫ f) i hi k) (q i j)‖ ≤ C := by
  classical
  obtain ⟨B, _, hnear⟩ := uniform_affine_bound_of_corpetReduction L f p reduction dense M hf
  choose C hC hq using fun ij : I × J => affine_polynomial_bound L B (q ij.1 ij.2)
  refine ⟨1 + ∑ ij, C ij, le_add_of_nonneg_right (Finset.sum_nonneg fun ij _ => hC ij), ?_⟩
  filter_upwards [hnear] with Y hY
  intro P n hn ht i hi
  obtain ⟨hy, hz⟩ := hY P n hn ht i hi
  refine ⟨hy, ?_⟩
  intro z h j
  refine (hq (i,j) _ (hz z h)).trans ?_
  exact (Finset.single_le_sum (f := C) (fun ij _ => hC ij)
    (Finset.mem_univ (i,j))).trans (le_add_of_nonneg_left zero_le_one)

end
end Q484.Main
