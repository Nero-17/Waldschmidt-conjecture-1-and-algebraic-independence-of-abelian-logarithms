import JPShiftMinorUnit
import JMShiftUltra

namespace Q484.Main

theorem shift_minor_place {K I : Type*} [NormedField K] [IsUltrametricDist K]
    [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (h : A.det ≠ 0) (v : I → K) (i : I)
    (X : K) (d : ℕ) (hx : ‖X‖ = 1) (hv : v i = X ^ d)
    (adjCost detCost : ℝ) (proximity : I → ℝ)
    (ha : ∀ k, ‖A.adjugate i k‖ ≤ (2 : ℝ) ^ adjCost)
    (hd : ‖A.det⁻¹‖ ≤ (2 : ℝ) ^ detCost)
    (he : ∀ k, ‖∑ j, A k j * v j‖ ≤ (2 : ℝ) ^ (-proximity k)) :
    ∃ k, proximity k ≤ adjCost + detCost := by
  obtain ⟨a, hs, hn⟩ := shift_minor_unit_normalized A h v i X d hx hv
  have hc : ∀ k ∈ Finset.univ, ‖a k‖ ≤ (2 : ℝ) ^ (adjCost + detCost) := by
    intro k _
    rw [hn k, div_eq_mul_inv, ← norm_inv, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (ha k) hd (norm_nonneg _) (by positivity)
  obtain ⟨k, _, hk⟩ := shift_ultra_term Finset.univ a (fun k => ∑ j, A k j * v j)
    hs (adjCost + detCost) proximity hc (fun k _ => he k)
  exact ⟨k, hk⟩

end Q484.Main
#print axioms Q484.Main.shift_minor_place