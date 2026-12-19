import Q484.FourierCut.Grid

namespace Q484.MixedSlots
open Finset
open scoped Classical

theorem threeShiftBoxNorm23 {I B : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
    (box : I → B) (block : Matrix I I ℂ) (C : ℝ) (hC : 0 ≤ C)
    (support : ∀ i j, box i ≠ box j → block i j = 0)
    (bound : ∀ b ∈ univ.image box, ∀ x : I → ℂ,
      (∑ i ∈ univ.filter (fun i => box i = b),
        ‖∑ j ∈ univ.filter (fun j => box j = b), block i j * x j‖ ^ 2) ≤
      C ^ 2 * ∑ i ∈ univ.filter (fun i => box i = b), ‖x i‖ ^ 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have split (f : I → ℝ) :
      (∑ b ∈ univ.image box, ∑ i ∈ univ.filter (fun i => box i = b), f i) =
      ∑ i, f i :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi) _
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← split (fun i => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) block x) i‖ ^ 2),
    ← split (fun i => ‖x i‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => le_trans ?_ (bound b hb (fun i => x i))
  apply le_of_eq
  refine Finset.sum_congr rfl fun i hi => ?_
  have hbi := (Finset.mem_filter.mp hi).2
  have eq : (∑ j ∈ univ.filter (fun j => box j = b), block i j * x j) =
      ∑ j, block i j * x j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hj'
    have hne : box i ≠ box j := fun h =>
      hj' (Finset.mem_filter.mpr ⟨hj, h.symm.trans hbi⟩)
    rw [support i j hne, zero_mul]
  rw [eq]
  rfl

#print axioms threeShiftBoxNorm23
end Q484.MixedSlots
