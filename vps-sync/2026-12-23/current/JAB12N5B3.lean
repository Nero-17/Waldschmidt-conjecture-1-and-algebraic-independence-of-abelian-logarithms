import JAB12N5A3
namespace Q484.Tensor
open scoped Classical
set_option maxHeartbeats 2000000

theorem pathFrobeniusAB {Letter Output : Type} [Fintype Output]
    (R s length : ℕ) (count : Fin s → ℕ) (hc : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Option (Fin (count i)) → List Letter)
    (hl : ∀ i j, (word i j).length ≤ length)
    (direction localization growth : ℝ) (hd : 0 ≤ direction) (hloc : 0 ≤ localization)
    (hg : 0 ≤ growth) (error : Output → ((i : Fin s) → Option (Fin (count i))) → ℂ)
    (he : ∀ o a, ‖error o a‖ ≤ (((∑ i, (word i (a i)).length) + 2 : ℕ) : ℝ) *
      ((direction + localization) * growth))
    (target loss : ℕ)
    (hcost : Real.sqrt (Fintype.card Output : ℝ) * (((3 * R + 1)^s : ℕ) : ℝ) *
      (((s * length + 2 : ℕ) : ℝ) * growth) ≤ (2:ℝ)^loss)
    (hdist : direction + localization ≤ 1 / (2:ℝ)^(loss + target)) :
    Real.sqrt (∑ o, ‖∑ a, error o a‖^2) ≤ 1 / (2:ℝ)^target := by
  let bound := (((3 * R + 1)^s : ℕ) : ℝ) *
      (((s * length + 2 : ℕ) : ℝ) * ((direction + localization) * growth))
  have hb : 0 ≤ bound := by unfold bound; positivity
  have hentry (o : Output) : ‖∑ a, error o a‖ ≤ bound :=
    pathTwoErrorsAB R s length count hc word hl direction localization growth hd hloc hg
      (error o) (he o)
  calc
    _ ≤ Real.sqrt (∑ _o : Output, bound^2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun o _ => pow_le_pow_left₀ (norm_nonneg _) (hentry o) 2)
    _ = Real.sqrt (Fintype.card Output : ℝ) * bound := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.sqrt_mul (by positivity),
        Real.sqrt_sq hb]
    _ = (Real.sqrt (Fintype.card Output : ℝ) * (((3 * R + 1)^s : ℕ) : ℝ) *
        (((s * length + 2 : ℕ) : ℝ) * growth)) * (direction + localization) := by
      unfold bound
      ring
    _ ≤ (2:ℝ)^loss * (1 / (2:ℝ)^(loss+target)) :=
      mul_le_mul hcost hdist (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

theorem precisionPairAB (direction localization : ℝ) (precision loss target : ℕ)
    (h : loss + target + 1 ≤ precision)
    (hd : direction ≤ 1 / (2:ℝ)^precision)
    (hl : localization ≤ 1 / (2:ℝ)^precision) :
    direction + localization ≤ 1 / (2:ℝ)^(loss + target) := by
  have hp : 1 / (2:ℝ)^precision ≤ 1 / (2:ℝ)^(loss + target + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  refine (add_le_add (hd.trans hp) (hl.trans hp)).trans ?_
  rw [pow_succ]
  exact le_of_eq (by field_simp <;> ring)
end Q484.Tensor
