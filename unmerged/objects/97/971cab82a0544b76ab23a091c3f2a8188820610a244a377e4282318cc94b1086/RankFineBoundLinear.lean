import Mathlib

namespace Q484.Height
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {Y : Type*} [AddCommGroup Y] [Module ℤ_[p] Y]

private theorem rankFineBoundNorm (f : Y →+ ℚ_[p]) (C : ℝ) (bound : ∀ x, ‖f x‖ ≤ C)
    (y : Y) (a : ℤ_[p]) : ‖f (a • y)‖ ≤ ‖a‖ * C := by
  by_cases ha : a = 0
  · simp [ha]
  let u := PadicInt.unitCoeff ha
  let n := a.valuation
  have he : a = ((p^n : ℕ) : ℤ_[p]) * (u : ℤ_[p]) := by
    rw [Nat.cast_pow,mul_comm]
    exact PadicInt.unitCoeff_spec ha
  have hu : ‖(u : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
  rw [he,mul_smul,Nat.cast_smul_eq_nsmul,map_nsmul,nsmul_eq_mul,norm_mul,norm_mul,hu,mul_one]
  have hn : ‖((p^n : ℕ) : ℤ_[p])‖ = ‖((p^n : ℕ) : ℚ_[p])‖ := by
    change ‖((((p^n : ℕ) : ℤ_[p])) : ℚ_[p])‖ = _
    rw [PadicInt.coe_natCast]
  rw [hn]
  exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)

theorem rankFineBoundSmul (f : Y →+ ℚ_[p]) (bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (a : ℤ_[p]) (y : Y) : f (a • y) = a • f y := by
  obtain ⟨C,hC⟩ := bound
  have hc : Continuous (fun b : ℤ_[p] => f (b • y)) := by
    rw [continuous_iff_continuousAt]
    intro b
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun x => ?_)
      (show Tendsto (fun x : ℤ_[p] => dist x b * C) (𝓝 b) (𝓝 0) from by
        simpa using (((continuous_id.dist continuous_const).tendsto b).mul_const C :
          Tendsto (fun x : ℤ_[p] => dist x b * C) (𝓝 b) (𝓝 (dist b b * C))))
    rw [dist_eq_norm,dist_eq_norm,← map_sub,← sub_smul]
    exact rankFineBoundNorm f C hC y (x-b)
  refine DenseRange.induction_on PadicInt.denseRange_natCast a
    (isClosed_eq hc (show Continuous (fun z : ℤ_[p] => z • f y) from
      (continuous_subtype_val : Continuous (fun z : ℤ_[p] => (z : ℚ_[p]))).mul continuous_const)) ?_
  intro n
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]

noncomputable def rankFineBoundLinear (f : Y →+ ℚ_[p]) (bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Y →ₗ[ℤ_[p]] ℚ_[p] where
  toFun := f
  map_add' := f.map_add
  map_smul' := rankFineBoundSmul f bound

#print axioms rankFineBoundLinear
end Q484.Height
