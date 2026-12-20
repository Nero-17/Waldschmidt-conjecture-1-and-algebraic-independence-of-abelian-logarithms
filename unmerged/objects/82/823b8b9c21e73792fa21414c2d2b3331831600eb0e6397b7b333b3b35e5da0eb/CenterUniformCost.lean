import Q484.AddChange.IntegerCost
import Q484.SingleCrystal.ChainHalf
namespace Q484.JointCrystal
open NumberField Q484.Local Q484.AddChange Q484.MovingCompare
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem centerUniformCost (bits : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ v : FinitePlace F, ∀ x : F, v ((2:F)^bits*x) ≤ 1 → v x ≤ Real.exp (f v)) ∧
      ∀ s, coefficientCost s f (fun _ => Real.log A) ≤ bits * Real.log 2 + Real.log A := by
  let n : ℕ := 2^bits
  have hn : 0 < n := by unfold n; positivity
  refine ⟨fun v => Real.log ((v (n : F))⁻¹),integerLog_nonneg n,?_,?_⟩
  · intro v x hx
    have hp : 0 < v (n:F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _)
      (Ne.symm ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hn.ne')))
    rw [Real.exp_log (inv_pos.mpr hp),← one_div,le_div_iff₀ hp,mul_comm,← map_mul]
    simpa [n] using hx
  · intro s
    unfold coefficientCost
    rw [← Finset.sum_mul,infinite_weight_normalized,one_mul]
    exact add_le_add (by simpa [n,Real.log_pow] using integerCost_le n hn s) le_rfl

theorem centerBinaryCost (f : FinitePlace F → ℝ) (a : ℝ) (s : Finset (FinitePlace F)) :
    coefficientCost s (fun v => f v / Real.log 2) (fun _ => a / Real.log 2) =
      coefficientCost s f (fun _ => a) / Real.log 2 := by
  unfold coefficientCost
  rw [add_div,Finset.sum_div,Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => div_right_comm _ _ _
  · exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

theorem centerBinaryBound (a : ℝ) : (2:ℝ)^(a / Real.log 2) = Real.exp a := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
end
end Q484.JointCrystal
