import Q484.Crystal.ExceptionNeroFirstPeriodLie

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology Q484.HeightGrid Q484.HeightFull.MarkedArchClassical
open scoped Classical

noncomputable def firstParameter (X Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else -2 * X z / Y z

theorem firstParameter_deriv {S U X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S U X Y ζ ⊤) (diff : Differentiable ℂ S) (hu : Continuous U)
    (dz : ∀ q, S q ≠ 0 → HasDerivAt ζ (-X q) q) :
    HasDerivAt (firstParameter X Y) 1 0 := by
  have hr : Tendsto (fun z => z * ζ z) (𝓝[≠] 0) (𝓝 1) := by
    simpa using residue_logDeriv diff 0 d.zero (by rw [d.one.deriv]; exact one_ne_zero)
      ζ (fun z hz => by rw [(d.ds z (by trivial) hz).deriv, mul_div_cancel_right₀ _ hz])
  have ht : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hf : Tendsto (firstRegular ζ X Y) (𝓝[≠] 0) (𝓝 0) := by
    simpa [firstRegular] using
      ((firstRegular_deriv d diff hu dz).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have h := (hr.add (ht.mul hf)).inv₀ (by simp)
  rw [zero_mul, add_zero, inv_one] at h
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hn
  have hne : z ≠ 0 := hn
  change (z * ζ z + z * firstRegular ζ X Y z)⁻¹ = _
  simp only [slope_def_field,firstParameter,firstRegular,if_neg hne,eq_self,if_true,sub_zero]
  rw [show z * ζ z + z * (-ζ z - Y z / (2 * X z)) =
    -(z * (Y z / (2 * X z))) by ring]
  simp only [inv_neg, mul_inv_rev, inv_inv, div_eq_mul_inv]
  ring

#print axioms firstParameter_deriv

theorem firstPeriodChartLie {S U X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S U X Y ζ ⊤) (diff : Differentiable ℂ S) (hu : Continuous U)
    (dz : ∀ q, S q ≠ 0 → HasDerivAt ζ (-X q) q) :
    HasFDerivAt (fun p : ℂ × ℂ => (firstParameter X Y p.1, p.2 + firstRegular ζ X Y p.1))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (0 : ℂ × ℂ) := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (firstParameter X Y) (ContinuousLinearMap.id ℂ ℂ)
      (Prod.fst (0 : ℂ × ℂ)) := by
    convert (firstParameter_deriv d diff hu dz).hasFDerivAt using 1
    ext x
    simp
  exact (h₂.comp (0 : ℂ × ℂ) h₁).prodMk (firstPeriodLie d diff hu dz)

#print axioms firstPeriodChartLie
end Q484.Crystal.NeroFirstCopy
