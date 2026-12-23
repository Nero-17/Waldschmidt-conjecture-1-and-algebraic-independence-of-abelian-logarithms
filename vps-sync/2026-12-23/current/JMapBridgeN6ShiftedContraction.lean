import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace
variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- N6Kodaira, TeX 854. Use the geometric completion ι and its denseU,
   with L the embedded sum of adjoint-derivative composites. Supply q,
   hq, strict and approx from the actual shifted approximate inverse on
   the smooth core. No inverse on the completion is required. -/
theorem n6ShiftedContraction [CompleteSpace U] (ι : E →ₗᵢ[ℝ] U)
    (L : E →ₗ[ℝ] U) (denseU : DenseRange ι) (q : ℝ) (hq : 0 ≤ q)
    (strict : q < 1)
    (approx : ∀ v : E, ∃ w : E, ‖ι v - (ι w + L w)‖ ≤ q * ‖ι v‖) :
    DenseRange (fun w => ι w + L w) ∧
    ∀ x : U, (∀ v : E, ⟪x, ι v + L v⟫_ℝ = 0) → x = 0 := by
  have weak : ∀ x : U, (∀ v : E, ⟪x, ι v + L v⟫_ℝ = 0) → x = 0 := by
    intro x orth
    have bound : ‖⟪x,x⟫_ℝ‖ ≤ ‖x‖ * (q * ‖x‖) := by
      refine denseU.induction_on (p := fun y => ‖⟪x,y⟫_ℝ‖ ≤ ‖x‖ * (q * ‖y‖))
        x (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro v
      obtain ⟨w,hw⟩ := approx v
      have val : ⟪x, ι v - (ι w + L w)⟫_ℝ = ⟪x, ι v⟫_ℝ := by
        rw [inner_sub_right, orth w, sub_zero]
      rw [← val]
      exact (norm_inner_le_norm (𝕜 := ℝ) x (ι v - (ι w + L w))).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg x))
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      pow_two] at bound
    by_contra ne
    have pos := norm_pos_iff.mpr ne
    exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_left
      (mul_lt_of_lt_one_left pos strict) pos)
  refine ⟨?_, weak⟩
  let S : E →ₗ[ℝ] U := ι.toLinearMap + L
  have full : (LinearMap.range S).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    apply weak x
    intro v
    rw [real_inner_comm]
    exact hx (S v) (LinearMap.mem_range_self S v)
  intro x
  change x ∈ (LinearMap.range S).topologicalClosure
  rw [full]
  exact Submodule.mem_top

/- At n6WeakHarmonicJet.shifted take the zero lift. Instantiate Dc,Ac
   with the same core operators as in the first-order tests. The separate
   first and sections arguments still require the geometric kernel and
   section identifications at the original call. -/
theorem n6ShiftedCoreLift [CompleteSpace U] {I : Type*} [Fintype I]
    (Dc Ac : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U) (denseU : DenseRange ιU)
    (q : ℝ) (hq : 0 ≤ q) (strict : q < 1)
    (approx : ∀ v : E, ∃ w : E,
      ‖ιU v - (ιU w + ιU (∑ i, Ac i (Dc i w)))‖ ≤ q * ‖ιU v‖) :
    ∀ x : U, (∀ v : E, ⟪x, ιU v + ιU (∑ i, Ac i (Dc i v))⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ιU v⟫_ℝ = ⟪ιU u, ιU v⟫_ℝ := by
  let L := ιU.toLinearMap.comp (∑ i, (Ac i).comp (Dc i))
  have evalL (v : E) : L v = ιU (∑ i, Ac i (Dc i v)) := by
    simp only [L,LinearMap.comp_apply,LinearMap.sum_apply,LinearIsometry.coe_toLinearMap]
  have app : ∀ v : E, ∃ w : E, ‖ιU v - (ιU w + L w)‖ ≤ q * ‖ιU v‖ := by
    simpa only [evalL] using approx
  intro x test
  have zero := (n6ShiftedContraction ιU L denseU q hq strict app).2 x
    (fun v => by rw [evalL]; exact test v)
  exact ⟨0,fun v => by rw [zero,map_zero]⟩

#print axioms n6ShiftedContraction
#print axioms n6ShiftedCoreLift
end Q484.PackSeven
