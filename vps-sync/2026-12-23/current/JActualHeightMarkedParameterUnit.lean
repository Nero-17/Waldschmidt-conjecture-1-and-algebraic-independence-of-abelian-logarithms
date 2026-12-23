import JActualHeightMarkedLeading
namespace Q484.Height
theorem actualMarkedParameterUnit {K : Type*} [NormedField K]
    (A B d : K) (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hd : d ≠ 0) :
    let t := -(A / d^2) / (B / d^3)
    t ≠ 0 ∧ ∃ u : K, ‖u‖ = 1 ∧ d = t * u := by
  intro t
  have a : A ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have b : B ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have e : d = t * (-B / A) := by
    unfold t
    field_simp
    <;> ring
  refine ⟨fun h => hd (e.trans (by rw [h,zero_mul])), -B / A,?_,e⟩
  rw [norm_div,norm_neg,ha,hb,div_one]
end Q484.Height
