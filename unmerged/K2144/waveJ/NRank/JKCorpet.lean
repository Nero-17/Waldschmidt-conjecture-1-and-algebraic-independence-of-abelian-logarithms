import JNRankCorpet
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    (L : Type) [NontriviallyNormedField L] [Algebra K L]
    (f : A.variety.left ⟶ space I K)
variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] [IsClosedImmersion f]

theorem uniform_affine_bound_of_corpetReduction (reduction : corpetReduction)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : A.pointsOver L in 𝓝 0, ∀ (P : A.pointsOver L) (n : ℕ),
      0 < n → n • P = 0 → ∀ i : I, inChart (P.toMul.left ≫ f) i →
      ∃ hi : inChart ((P+Y).toMul.left ≫ f) i,
      ∀ z, Normalized ((P+Y).toMul.left ≫ f) z →
      ∀ k : I, ‖affineCoord ((P+Y).toMul.left ≫ f) i hi k‖ ≤ B := by
  obtain ⟨c, hc, hnear⟩ := uniform_torsion_near_of_corpetReduction L f p reduction dense M hf
  refine ⟨1 / c, one_div_pos.mpr hc, ?_⟩
  filter_upwards [hnear] with Y hY
  intro P n hn ht i hi
  obtain ⟨hy, hz⟩ := hY P n hn ht i hi
  refine ⟨hy, ?_⟩
  intro z h k
  apply (le_div_iff₀ hc).2
  calc
    _ ≤ ‖affineCoord ((P+Y).toMul.left ≫ f) i hy k‖ * ‖z i‖ :=
      mul_le_mul_of_nonneg_left (hz z h) (norm_nonneg _)
    _ = ‖z k‖ := by
      rw [mul_comm, ← norm_mul]
      exact congrArg (fun x : L => ‖x‖) (by first | exact h.chart i hy k | exact (h.chart i hy k).symm)
    _ ≤ 1 := h.bound k

end
end Q484.Main
