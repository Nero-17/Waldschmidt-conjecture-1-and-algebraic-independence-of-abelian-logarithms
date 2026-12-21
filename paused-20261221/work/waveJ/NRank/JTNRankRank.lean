import Mathlib
namespace Q484.JTNRank
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]
theorem kernel_lower (A : Matrix I J K) : Fintype.card J - Fintype.card I ≤ Module.finrank K (LinearMap.ker A.toLin') := by
  have h := A.toLin'.finrank_range_add_finrank_ker
  have b := Submodule.finrank_le (LinearMap.range A.toLin')
  rw [Module.finrank_pi] at h b
  omega
theorem common_relation (A : Matrix I J K) (h : Fintype.card I < Fintype.card J) :
    ∃ x : J → K, x ≠ 0 ∧ ∀ i, ∑ j, A i j * x j = 0 := by
  have hp : 0 < Module.finrank K (LinearMap.ker A.toLin') :=
    lt_of_lt_of_le (Nat.sub_pos_of_lt h) (kernel_lower A)
  letI : Nontrivial (LinearMap.ker A.toLin') := Module.finrank_pos_iff.mp hp
  obtain ⟨x, hx⟩ := exists_ne (0 : LinearMap.ker A.toLin')
  refine ⟨x.val, fun he => hx (Subtype.ext he), fun i => ?_⟩
  have he : A.toLin' x.val = 0 := x.property
  rw [Matrix.toLin'_apply] at he
  exact congrFun he i
end Q484.JTNRank

