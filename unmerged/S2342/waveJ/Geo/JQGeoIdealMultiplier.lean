import JQGeoIdealThreshold
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

/-- Q484 lines 4700, 4713–4718. The local exponent can be negative.
The multiplier is selected once for all the finite balls and discs. -/
theorem multiplier_of_signed_ball_threshold (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (radius : I → FinitePlace K → ℝ) (w₀ : InfinitePlace K)
    (r : InfinitePlace K → ℝ) (e : FinitePlace K → ℤ)
    (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 0 < (Ideal.absNorm (q v) : ℝ))
    (he : ∀ v ∈ s, Finset.univ.inf' Finset.univ_nonempty (fun i : I => radius i v) =
      (Ideal.absNorm (q v) : ℝ) ^ (-e v))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = radius i v)
    (compat : ∀ v ∈ s, ∀ i j, radius i v ≤ radius j v →
      v (center i v - center j v) ≤ radius j v)
    (hp : ∀ w, 0 < r w)
    (ht : Real.log (((Ideal.absNorm (∏ v ∈ s, q v ^ (e v).toNat) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, q v ^ (-e v).toNat)) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center i v) ≤ radius i v) ∧
      ‖w₀.embedding ξ - 1 / 2‖ ≤ r w₀ ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w := by
  classical
  let c : InfinitePlace K → ℂ := fun w => if w = w₀ then 1 / 2 else 0
  have hc : ∀ w, w.IsReal → (c w).im = 0 := by
    intro w _
    by_cases hw : w = w₀ <;> simp [c, hw]
  have localEq (v : FinitePlace K) (hv : v ∈ s) :
      Finset.univ.inf' Finset.univ_nonempty (fun i : I => radius i v) =
        (Ideal.absNorm (q v ^ (-e v).toNat) : ℝ) / Ideal.absNorm (q v ^ (e v).toNat) := by
    rw [he v hv, map_pow, map_pow, Nat.cast_pow, Nat.cast_pow]
    have key : -e v = ((-e v).toNat : ℤ) - ((e v).toNat : ℤ) := by omega
    conv_lhs => rw [key, zpow_sub₀ (hq v hv).ne', zpow_natCast, zpow_natCast]
  obtain ⟨ξ, ho, hi, hw⟩ := simultaneous_balls_of_ideal_threshold h K I s center radius c r
    (fun v => q v ^ (e v).toNat) (fun v => q v ^ (-e v).toNat)
    (fun v hv => by simp only [map_pow, Nat.cast_pow]; exact pow_pos (hq v hv) _)
    (fun v hv => by simp only [map_pow, Nat.cast_pow]; exact pow_pos (hq v hv) _)
    localEq hr compat hc hp ht
  refine ⟨ξ, ho, hi, ?_, ?_⟩
  · simpa [c] using hw w₀
  · intro w hne
    simpa [c, hne] using hw w
#print axioms multiplier_of_signed_ball_threshold
end Q484.Refs25
