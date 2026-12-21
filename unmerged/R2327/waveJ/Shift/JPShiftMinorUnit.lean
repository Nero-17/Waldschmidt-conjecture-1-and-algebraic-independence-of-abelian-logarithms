import JMShiftMinor
import JMShiftUnit

namespace Q484.Main

theorem shift_minor_unit_normalized
    {K I : Type*} [NormedField K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (h : A.det ≠ 0) (v : I → K) (i : I)
    (X : K) (d : ℕ) (hx : ‖X‖ = 1) (hv : v i = X ^ d) :
    ∃ a : I → K,
      (∑ k, a k * (∑ j, A k j * v j)) = 1 ∧
      ∀ k, ‖a k‖ = ‖A.adjugate i k‖ / ‖A.det‖ := by
  obtain ⟨a, ha, hn⟩ := shift_normalize_coordinate Finset.univ
    (fun k => A.det⁻¹ * A.adjugate i k)
    (fun k => ∑ j, A k j * v j) X d hx
    ((shift_minor_evaluation A h v i).trans hv)
  refine ⟨a, ha, fun k => ?_⟩
  rw [hn k, norm_mul, norm_inv, div_eq_mul_inv, mul_comm]

end Q484.Main

#print axioms Q484.Main.shift_minor_unit_normalized
