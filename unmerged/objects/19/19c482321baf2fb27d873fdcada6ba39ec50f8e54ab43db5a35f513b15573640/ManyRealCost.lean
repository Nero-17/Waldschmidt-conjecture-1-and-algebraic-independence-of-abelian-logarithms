import Q484.JointCrystal.CurveWindowTrace

namespace Q484.JointCrystal

theorem many_real_cost {J : Type} [Fintype J] [Nonempty J]
    (m q : ℕ) (t ideal diam delta overhead γ : ℝ)
    (ht : 0 ≤ t) (hi : 0 ≤ ideal) (hd : 0 ≤ diam) (hd' : 0 ≤ delta)
    (hg : 2 + 4 * delta + 2 * overhead < t * γ)
    (hq : (m : ℝ) * (4 * (1 + t * ideal +
      diam * (Real.log (Fintype.card J) / Real.log 2))) ≤ q) :
    let size := t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2)
    let D := 4 * (1 + size)
    let tol := Real.log 2 / (3 * D)
    0 < D ∧ (m : ℝ) * D ≤ q ∧ tol < 1 ∧
      (3 / Real.log 2) * tol + D⁻¹ < 1 ∧ 0 ≤ size ∧
      ((3 / Real.log 2) * tol + D⁻¹) * size ≤ 1 ∧
      1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2 := by
  intro size D tol
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hs : 0 ≤ size := add_nonneg (mul_nonneg ht hi)
    (mul_nonneg hd (div_nonneg (Real.log_nonneg hc) h2.le))
  have hD : 0 < D := by unfold D; positivity
  have eq : (3 / Real.log 2) * tol + D⁻¹ = 2 / D := by
    unfold tol
    field_simp
    <;> ring
  rw [eq]
  refine ⟨hD,?_,?_,?_,hs,?_,?_⟩
  · simpa only [D,size,add_assoc] using hq
  · apply (div_lt_iff₀ (by positivity : 0 < 3 * D)).mpr
    unfold D
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [div_lt_iff₀ hD]
    unfold D
    linarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    unfold D
    linarith
  · have h3 : Real.log 3 / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ h2]
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2 * 2)
      rw [Real.log_mul (by norm_num) (by norm_num)] at h
      linarith
    linarith [mul_le_mul_of_nonneg_left h3 hd']

end Q484.JointCrystal
