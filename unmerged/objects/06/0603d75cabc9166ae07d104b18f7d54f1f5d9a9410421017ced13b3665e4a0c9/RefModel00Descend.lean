import Q484.Crystal.ExceptionNeroFirstCMPlaceModel

namespace Q484.Crystal.NeroFirstCopy
open Polynomial

theorem refModel00Descend (k : Type) {K : Type} [Field k] [Field K]
    [CharZero k] [CharZero K] [Algebra k K] [IsAlgClosed k]
    (ζ : K) (hz : ζ ^ 2 + ζ + 1 = 0) :
    ∃ v : k, v ^ 2 + v + 1 = 0 ∧ algebraMap k K v = ζ ∧
      (firstCMCurve v).map (algebraMap k K) = firstCMCurve ζ := by
  have hn : (X ^ 2 + X + 1 : k[X]).natDegree = 2 := by compute_degree <;> norm_num
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : k[X])
    (by rw [hn]; decide)
  have he : v ^ 2 + v + 1 = 0 := by
    simpa [Polynomial.IsRoot] using hv
  have hm : (algebraMap k K v) ^ 2 + algebraMap k K v + 1 = 0 := by
    simpa using congrArg (algebraMap k K) he
  have hf : (ζ - algebraMap k K v) * (ζ + 1 + algebraMap k K v) = 0 := by
    linear_combination hz - hm
  have hex : ∃ w : k, w ^ 2 + w + 1 = 0 ∧ algebraMap k K w = ζ := by
    rcases mul_eq_zero.mp hf with h | h
    · exact ⟨v, he, (sub_eq_zero.mp h).symm⟩
    · refine ⟨-1 - v, ?_, ?_⟩
      · linear_combination he
      · rw [map_sub, map_neg, map_one]
        linear_combination -h
  obtain ⟨w, hw, hmap⟩ := hex
  refine ⟨w, hw, hmap, ?_⟩
  rw [← hmap, WeierstrassCurve.ext_iff]
  simp [firstCMCurve] <;> rfl

#print axioms refModel00Descend
end Q484.Crystal.NeroFirstCopy
