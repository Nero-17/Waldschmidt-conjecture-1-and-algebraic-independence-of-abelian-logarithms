import Q484.HeightFull.MarkedCurveConstants
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Real
open scoped Classical
theorem markedFiniteRadius (F : Type) [Field F] [NumberField F] (M N : ℕ)
    (hm : 0 < M) (hn : 0 < N) :
    let r := fun v : FinitePlace F => 2*log ((v ((M*N:ℕ):F))⁻¹)
    (∀ v, 0 ≤ r v) ∧
    (∀ s, coefficientCost s r (fun _ => 0) ≤ 2*log (M*N:ℕ)) ∧
    ∀ v, exp (r v) = (v (M:F))⁻¹^2 * (v (N:F))⁻¹^2 := by
  intro r
  refine ⟨fun v => mul_nonneg (by norm_num) (integerLog_nonneg _ v),?_,?_⟩
  · intro s
    unfold coefficientCost
    simp only [r,mul_zero,Finset.sum_const_zero,add_zero,mul_div_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (integerCost_le (F:=F) (M*N) (mul_pos hm hn) s) (by norm_num)
  intro v
  have hv : 0 < v ((M*N:ℕ):F) := v.val.pos (Nat.cast_ne_zero.mpr (mul_pos hm hn).ne')
  unfold r
  rw [two_mul,exp_add,exp_log (inv_pos.mpr hv),← sq,Nat.cast_mul,map_mul,mul_inv,mul_pow]
#print axioms markedFiniteRadius
end Q484.HeightFull
