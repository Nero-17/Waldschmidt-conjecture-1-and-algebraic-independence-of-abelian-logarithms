import Q484.JointCrystal.ManyPairSymbolicRows

namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Readout MvPolynomial Q484.Signed.Direct NumberField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem manyPairFixedPolynomial {K A I : Type} [Field K] [NumberField K] [Fintype I]
    (p : I → MvPolynomial A K) :
    ∃ (D : ℕ) (B : ℝ), 0 ≤ B ∧ (∀ i, (p i).totalDegree ≤ D) ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (σ : F →ₐ[ℚ] ℂ) (i : I),
        (MvPolynomial.map (algebraMap K F) (p i)).totalDegree ≤ D ∧
        nodeMass σ 1 (MvPolynomial.map (algebraMap K F) (p i)) ≤ B := by
  obtain ⟨D,hD⟩ := (Set.finite_range fun i => (p i).totalDegree).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range fun z : (K →ₐ[ℚ] ℂ) × I => nodeMass z.1 1 (p z.2)).bddAbove
  refine ⟨D,max B 0,le_max_right _ _,fun i => hD ⟨i,rfl⟩,?_⟩
  intro F _ _ _ σ i
  constructor
  · simpa only [totalDegree,support_map_of_injective _ (algebraMap K F).injective]
      using (show (p i).totalDegree ≤ D from hD ⟨i,rfl⟩)
  · let τ := (σ.toRingHom.comp (algebraMap K F)).toRatAlgHom
    have h : nodeMass τ 1 (p i) ≤ B := hB ⟨(τ,i),rfl⟩
    rw [gridNodeSimplex,map_map]
    rw [gridNodeSimplex] at h
    exact h.trans (le_max_left _ _)

theorem manyPairInfiniteBound {F : Type} [Field F] [NumberField F] (σ : F →ₐ[ℚ] ℂ)
    (z : F) {B : ℝ} (h : ∀ w : InfinitePlace F, ‖w.embedding z‖ ≤ B) : ‖σ z‖ ≤ B := by
  have hh := h (InfinitePlace.mk σ.toRingHom)
  rw [InfinitePlace.norm_embedding_eq] at hh
  exact hh

#print axioms manyPairFixedPolynomial
#print axioms manyPairInfiniteBound
end
end Q484.JointCrystal
