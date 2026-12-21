import JQCMFinite
open Finset
namespace Q484.JointCrystal
variable {F : Type*} [NormedField F]

theorem cm_triangle_eq_cauchy_sum (a b : ℕ → F) (n : ℕ) :
    cm_triangle a b n =
    ∑ k ∈ range n, ∑ i ∈ range (k + 1), a i * b (k - i) := by
  unfold cm_triangle
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
          if i + j = k then a i * b j else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp [Finset.sum_ite_eq, Finset.mem_range]
    _ = ∑ k ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n,
          if i + j = k then a i * b j else 0 := by
      simp_rw [show ∀ i, (∑ j ∈ range n, ∑ k ∈ range n,
          if i + j = k then a i * b j else 0) =
          ∑ k ∈ range n, ∑ j ∈ range n,
          if i + j = k then a i * b j else 0 from
          fun i => Finset.sum_comm]
      exact Finset.sum_comm
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      have hkn := mem_range.mp hk
      rw [← Finset.sum_subset
        (show range (k + 1) ⊆ range n from range_mono (by omega))
        (f := fun i => ∑ j ∈ range n, if i + j = k then a i * b j else 0)
        (by
          intro i _ hi
          simp only [mem_range] at hi
          exact sum_eq_zero fun j _ => if_neg (by omega))]
      refine sum_congr rfl fun i hi => ?_
      have hik := mem_range.mp hi
      rw [Finset.sum_eq_single_of_mem (k - i)
        (mem_range.mpr (by omega))
        (fun j _ hj => if_neg (by omega))]
      exact if_pos (by omega)

theorem cm_triangle_eq_of_coefficients (a b c d : ℕ → F)
    (h : ∀ k, (∑ i ∈ range (k + 1), a i * b (k-i)) =
      ∑ i ∈ range (k + 1), c i * d (k-i)) :
    cm_triangle a b = cm_triangle c d := by
  funext n
  rw [cm_triangle_eq_cauchy_sum, cm_triangle_eq_cauchy_sum]
  exact sum_congr rfl (fun k _ => h k)

end Q484.JointCrystal
