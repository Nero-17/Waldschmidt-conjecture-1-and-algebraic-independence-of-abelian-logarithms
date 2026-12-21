import JLGeoBallCommon
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

/-- Q484 lines 4700 and 4713–4718. The fractional ideal is represented
by numerator and denominator factors. Either factor can be the unit ideal. -/
theorem finite_radius_ideal_log {K : Type} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (a b : FinitePlace K → Ideal (𝓞 K))
    (ha : ∀ v ∈ s, 0 < (Ideal.absNorm (a v) : ℝ))
    (hb : ∀ v ∈ s, 0 < (Ideal.absNorm (b v) : ℝ)) :
    (∑ v ∈ s, Real.log ((Ideal.absNorm (b v) : ℝ) / Ideal.absNorm (a v)) /
      finrank ℚ K) =
      -Real.log (((Ideal.absNorm (∏ v ∈ s, a v) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, b v)) ^ (finrank ℚ K : ℝ)⁻¹) := by
  have pa : 0 < ∏ v ∈ s, (Ideal.absNorm (a v) : ℝ) := Finset.prod_pos ha
  have pb : 0 < ∏ v ∈ s, (Ideal.absNorm (b v) : ℝ) := Finset.prod_pos hb
  rw [map_prod, map_prod, Nat.cast_prod, Nat.cast_prod,
    Real.log_rpow (div_pos pa pb), Real.log_div pa.ne' pb.ne']
  have aux : (∑ v ∈ s, Real.log ((Ideal.absNorm (b v) : ℝ) / Ideal.absNorm (a v))) =
      (∑ v ∈ s, Real.log (Ideal.absNorm (b v) : ℝ)) -
        ∑ v ∈ s, Real.log (Ideal.absNorm (a v) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v hv => Real.log_div (hb v hv).ne' (ha v hv).ne')
  rw [← Finset.sum_div, aux,
    Real.log_prod (fun v hv => (ha v hv).ne'),
    Real.log_prod (fun v hv => (hb v hv).ne')]
  ring

theorem simultaneous_balls_of_ideal_threshold (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (radius : I → FinitePlace K → ℝ) (c : InfinitePlace K → ℂ)
    (r : InfinitePlace K → ℝ) (a b : FinitePlace K → Ideal (𝓞 K))
    (ha : ∀ v ∈ s, 0 < (Ideal.absNorm (a v) : ℝ))
    (hb : ∀ v ∈ s, 0 < (Ideal.absNorm (b v) : ℝ))
    (he : ∀ v ∈ s, Finset.univ.inf' Finset.univ_nonempty (fun i : I => radius i v) =
      (Ideal.absNorm (b v) : ℝ) / Ideal.absNorm (a v))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = radius i v)
    (compat : ∀ v ∈ s, ∀ i j, radius i v ≤ radius j v →
      v (center i v - center j v) ≤ radius j v)
    (hc : ∀ w, w.IsReal → (c w).im = 0) (hp : ∀ w, 0 < r w)
    (ht : Real.log (((Ideal.absNorm (∏ v ∈ s, a v) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, b v)) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (x - center i v) ≤ radius i v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w := by
  apply simultaneous_finite_ball_families h K I s center radius c r hr compat hc hp
  have eq : (∑ v ∈ s, Real.log (Finset.univ.inf' Finset.univ_nonempty
        (fun i : I => radius i v)) / finrank ℚ K) =
      ∑ v ∈ s, Real.log ((Ideal.absNorm (b v) : ℝ) / Ideal.absNorm (a v)) /
        finrank ℚ K := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [he v hv]
  rw [eq, finite_radius_ideal_log s a b ha hb]
  linarith
#print axioms simultaneous_balls_of_ideal_threshold
end Q484.Refs25
