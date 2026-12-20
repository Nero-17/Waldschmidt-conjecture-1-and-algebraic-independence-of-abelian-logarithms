import Q484.Tensor.UniformDimensions
import Q484.MovingCompare.Packing

namespace Q484.Criterion
open Q484.Tensor Q484.Smooth Q484.MovingCompare Real

theorem dyadic_width {m N s H U a r : ℕ}
    (hx : N^m * H ≤ 2^(U/2)) (hu : 1024 ≤ U)
    (ha : a*r*H ≤ 2^U) (hd : 0 < Fintype.card (sliceData H m N s)) :
    let D := Fintype.card (sliceData H m N s)
    let ρ := ⌊(a:ℝ)*r*H*((U:ℝ)^500)⁻¹⌋₊
    D ≤ 2^U ∧ log D / log 2 ≤ (U:ℝ) ∧ a*(r*H)+ρ ≤ 2^(2*U^2) := by
  intro D ρ
  have data : Fin D ≃ sliceData H m N s := (Fintype.equivFin _).symm
  have hdU := uniform_data_le data rfl rfl hx
  have hw : ρ ≤ a*r*H := by
    have hU : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold ρ
    refine (Nat.floor_le (by positivity)).trans ?_
    simp only [Nat.cast_mul]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hU))
  refine ⟨hdU,?_,?_⟩
  · change 0 < D at hd
    rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hdU)
  · rw [← Nat.mul_assoc]
    calc
      _ ≤ 2^U + 2^U := Nat.add_le_add ha (hw.trans ha)
      _ = 2^(U+1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

#print axioms dyadic_width
end Q484.Criterion
