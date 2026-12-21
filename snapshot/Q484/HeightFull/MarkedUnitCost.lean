import Q484.AddChange.Restriction
import Q484.AddChange.BaseConstants
import Q484.AddChange.IntegerCost
import Q484.Local.CoefficientHeight

namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange

/-- Clear the exceptional places once over K, before choosing the extension. -/
theorem markedUnitCost {K : Type} [Field K] [NumberField K]
    (loss : FinitePlace K → ℝ) (arch : ℝ) (hn : ∀ v, 0 ≤ loss v)
    (hf : ∀ᶠ v in Filter.cofinite, loss v = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (w : FinitePlace F → FinitePlace K) (r : FinitePlace F → ℝ),
        (∀ v, 0 < r v) ∧ (∀ v z, v (algebraMap K F z) = (w v z)^r v) ∧
        ∀ s, coefficientCost s (fun v => loss (w v)*r v) (fun _ => arch) ≤ H := by
  obtain ⟨M,hM,hm⟩ := base_constants (fun v => Real.exp (loss v))
    (fun v => Real.one_le_exp_iff.mpr (hn v)) (by
      filter_upwards [hf] with v hv
      rw [hv, Real.exp_zero])
  refine ⟨max 0 (Real.log M + arch), le_max_left _ _, ?_⟩
  intro F _ _ _
  choose w r hr hw using fun v : FinitePlace F => finiteRestriction K v
  refine ⟨w,r,hr,hw,?_⟩
  intro s
  rw [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul]
  refine le_trans (add_le_add (le_trans ?_ (integerCost_le M hM s)) le_rfl)
    (le_max_right _ _)
  refine Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have he := hw v (M : K)
  rw [map_natCast] at he
  have hp : 0 < w v (M : K) := (w v).val.pos (Nat.cast_ne_zero.mpr hM.ne')
  have h := Real.log_le_log (Real.exp_pos _) (hm (w v))
  rw [Real.log_exp, Real.log_inv] at h
  rw [he, Real.log_inv, Real.log_rpow hp, ← mul_neg, mul_comm]
  exact mul_le_mul_of_nonneg_left h (hr v).le

end Q484.HeightFull
