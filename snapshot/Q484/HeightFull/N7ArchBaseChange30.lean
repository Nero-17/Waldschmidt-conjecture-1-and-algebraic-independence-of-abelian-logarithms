import Q484.MixedFull.CommonPhysical

namespace Q484.HeightFull
open NumberField
open scoped Classical

theorem n7ArchBaseChange30 {K T : Type} [Field K] [NumberField K] [Fintype T]
    (x : T → Kˣ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [Algebra K F] (σ : F →+* ℂ) (t : T),
      ‖σ (algebraMap K F (x t : K))‖ ≤ Real.exp H ∧
      ‖σ ((algebraMap K F (x t : K))⁻¹)‖ ≤ Real.exp H := by
  classical
  let cost := fun z : InfinitePlace K × T =>
    ‖z.1.embedding (x z.2 : K)‖ + ‖z.1.embedding ((x z.2 : K)⁻¹)‖
  let H := ∑ z : InfinitePlace K × T, cost z
  have hn (z : InfinitePlace K × T) : 0 ≤ cost z :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨H, Finset.sum_nonneg (fun z _ => hn z), ?_⟩
  intro F _ _ σ t
  let τ := σ.comp (algebraMap K F)
  have h : cost (InfinitePlace.mk τ, t) ≤ H :=
    Finset.single_le_sum (f := cost) (fun z _ => hn z) (Finset.mem_univ _)
  have hb := h.trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
    (Real.add_one_le_exp H))
  change ‖(InfinitePlace.mk τ).embedding (x t : K)‖ +
      ‖(InfinitePlace.mk τ).embedding ((x t : K)⁻¹)‖ ≤ _ at hb
  rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at hb
  rw [InfinitePlace.apply, InfinitePlace.apply] at hb
  have hb' : ‖σ (algebraMap K F (x t : K))‖ +
      ‖σ ((algebraMap K F (x t : K))⁻¹)‖ ≤ Real.exp H := by
    simpa [τ] using hb
  constructor
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb'
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb'

#print axioms n7ArchBaseChange30
end Q484.HeightFull
