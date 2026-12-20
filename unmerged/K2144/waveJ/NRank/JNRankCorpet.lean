import TorsionNearOfReduction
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

theorem uniform_torsion_near_of_corpetReduction (reduction : corpetReduction)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : A.pointsOver L in 𝓝 0, ∀ (P : A.pointsOver L) (n : ℕ),
      0 < n → n • P = 0 → ∀ i : I, inChart (P.toMul.left ≫ f) i →
      inChart ((P+Y).toMul.left ≫ f) i ∧
      ∀ z, Normalized ((P+Y).toMul.left ≫ f) z → c ≤ ‖z i‖ := by
  classical
  choose c hc hnear using torsion_near_of_corpetReduction L f p reduction dense M hf
  let s := insert (1 : ℝ) (Finset.univ.image c)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · have hm := s.min'_mem hs
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rw [← hi]
      exact hc i
  · filter_upwards [Filter.eventually_all.mpr hnear] with Y hY
    intro P n hn ht i hi
    obtain ⟨hy, hz⟩ := hY i P n hn ht hi
    refine ⟨hy, fun z h => le_trans ?_ (hz z h)⟩
    exact Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))

end
end Q484.Main
