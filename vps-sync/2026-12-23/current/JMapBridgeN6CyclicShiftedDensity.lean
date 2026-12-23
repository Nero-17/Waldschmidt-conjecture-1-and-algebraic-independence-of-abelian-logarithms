import Mathlib

namespace Q484.PackSeven
open Filter Topology
open scoped InnerProductSpace

/-- N6Kodaira (TeX 854), at the shifted input to n6WeakHarmonicJet:
use P v = ∑ i, Ac i (Dc i v) and restrict the shifted orthogonality to
each generator's invariant V. The geometric application still has to supply
positivity, stability and a bound R on each such V, then density of their span
in U. The first and sections inputs remain separate obligations. -/
theorem n6CyclicShiftedDensity {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ι : E →ₗᵢ[ℝ] U) (P : E →ₗ[ℝ] E) (V : Submodule ℝ E)
    (R : ℝ) (hR : 0 ≤ R)
    (pos : ∀ v ∈ V, 0 ≤ ⟪v, P v⟫_ℝ)
    (stable : ∀ v ∈ V, P v ∈ V)
    (bound : ∀ v ∈ V, ‖P v‖ ≤ R * ‖v‖)
    (x : U) (orth : ∀ v ∈ V, ⟪x, ι (v + P v)⟫_ℝ = 0) :
    ∀ v ∈ V, ⟪x, ι v⟫_ℝ = 0 := by
  let t : ℝ := ((1 + R)^2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 :=
    inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (1 + R)^2 by nlinarith [sq_nonneg R])
  have ht2 : t^2 * (1 + R)^2 = t := by
    have he : t * (1 + R)^2 = 1 := inv_mul_cancel₀ (by positivity)
    rw [pow_two t, mul_assoc, he, mul_one]
  have step (v : E) (hv : v ∈ V) :
      ‖v - t • (v + P v)‖ ^ 2 ≤ (1 - t) * ‖v‖ ^ 2 := by
    have hsum : ‖v + P v‖ ≤ (1 + R) * ‖v‖ := by
      rw [add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (bound v hv))
    have aux := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (sq_nonneg t)
    rw [mul_pow, ← mul_assoc, ht2] at aux
    rw [norm_sub_sq_real, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    linarith only [aux, mul_nonneg ht.le (pos v hv)]
  have iter (n : ℕ) : ∀ v ∈ V,
      ‖⟪x, ι v⟫_ℝ‖^2 ≤ (1 - t)^n * (‖x‖^2 * ‖v‖^2) := by
    induction n with
    | zero =>
      intro v _
      rw [pow_zero, one_mul, ← mul_pow]
      have h := norm_inner_le_norm (𝕜 := ℝ) x (ι v)
      rw [ι.norm_map] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    | succ n ih =>
      intro v hv
      have hh := ih (v - t • (v + P v))
        (V.sub_mem hv (V.smul_mem t (V.add_mem hv (stable v hv))))
      have pinv : ⟪x, ι (v - t • (v + P v))⟫_ℝ = ⟪x, ι v⟫_ℝ := by
        rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right,
          orth v hv, mul_zero, sub_zero]
      rw [pinv] at hh
      refine hh.trans ?_
      calc
        _ ≤ (1 - t)^n * (‖x‖^2 * ((1 - t) * ‖v‖^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (step v hv)
            (sq_nonneg _)) (pow_nonneg (sub_nonneg.mpr ht1) n)
        _ = _ := by rw [pow_succ]; ring
  intro v hv
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ht1)
    (sub_lt_self (1 : ℝ) ht)).mul_const (‖x‖^2 * ‖v‖^2)
  rw [zero_mul] at lim
  have hh : ‖⟪x, ι v⟫_ℝ‖^2 ≤ 0 := ge_of_tendsto' lim (fun n => iter n v hv)
  apply norm_eq_zero.mp
  simpa using (le_antisymm hh (sq_nonneg _))

#print axioms n6CyclicShiftedDensity
end Q484.PackSeven
