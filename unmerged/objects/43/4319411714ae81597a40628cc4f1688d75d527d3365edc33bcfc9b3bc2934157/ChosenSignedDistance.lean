import Q484.Criterion.SectionSpan
import Q484.QuantFull.PermuteDist
namespace Q484.QuantTheta
open Q484.MovingCompare Q484.Stopping Q484.Main Q484.Readout Q484.Criterion
open scoped Classical

variable {J σ : Type} [Fintype J] [Fintype σ] {k : ℕ}

theorem permuteRationalDistance (e : J ≃ (Fin k → σ))
    (F : Set ((Fin k → σ) → ℤ)) (c : (Fin k → σ) → ℚ)
    {x v : (Fin k → σ) → ℂ} {m : ℕ} (hm : 0 < m)
    (a : ℂ) (hcard : Real.sqrt (Fintype.card J : ℝ) * ‖a‖ ≤ (m:ℝ))
    (hv : v ∈ equationSpace ℂ F) (hc : continuousRationalFunctional ℂ c v = 0)
    (hx : ‖x-v‖ ≤ ((2:ℝ)^(m^4))⁻¹ / (m:ℝ)) :
    Metric.infDist (WithLp.toLp 2 ((a • x) ∘ e) : EuclideanSpace ℂ J)
      (complexSpace (pull e (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))) : Set _) ≤
        (2:ℝ)^(-((m:ℝ)^4)) := by
  have hz : v ∈ equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap :=
    ⟨hv,hc⟩
  have hmem : WithLp.toLp 2 (v ∘ e) ∈
      complexSpace (pull e (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))) := by
    clear hx hv hc
    rw [rational_section_complexify] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have hm : w ∘ e ∈ pull e ((equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))) := by
        change (w ∘ e) ∘ e.symm ∈ (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))
        rw [show (w ∘ e) ∘ e.symm = w by funext i; simp]
        exact hw
      exact Submodule.subset_span ⟨⟨w ∘ e, hm⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  have hscaled : WithLp.toLp 2 ((a • v) ∘ e) ∈
      complexSpace (pull e (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))) :=
    Submodule.smul_mem _ a hmem
  refine (Metric.infDist_le_dist_of_mem hscaled).trans ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine le_trans ?_ (show Real.sqrt (Fintype.card J : ℝ) * ‖a • x - a • v‖ ≤ (2:ℝ)^(-((m:ℝ)^4)) from ?_)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    change ∑ i : J, ‖(a • x - a • v) (e i)‖ ^ 2 ≤ _
    calc
      _ ≤ ∑ _i : J, ‖a • x - a • v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (a • x - a • v) (e i)) _
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  · rw [Real.rpow_neg (by norm_num), ← Nat.cast_pow, Real.rpow_natCast]
    rw [← smul_sub,norm_smul,← mul_assoc,mul_comm _ ‖x-v‖]
    exact (mul_le_mul_of_nonneg_left hcard (norm_nonneg _)).trans ((le_div_iff₀ (by positivity : 0 < (m:ℝ))).mp hx)

#print axioms permuteRationalDistance
end Q484.QuantTheta
