import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic

open InnerProductSpace
namespace Q484.Projection

private theorem n6BKEnergy {a x y z : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : a * x^2 ≤ y^2) (he : y^2 ≤ z*x) :
    Real.sqrt a * y ≤ z := by
  have hs : Real.sqrt a * x ≤ y := by
    apply (sq_le_sq₀ (by positivity) hy).mp
    rw [mul_pow, Real.sq_sqrt ha.le]
    exact h
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hz
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    Real.sqrt a * y * y = Real.sqrt a * y^2 := by ring
    _ ≤ Real.sqrt a * (z*x) := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
    _ = z * (Real.sqrt a * x) := by ring
    _ ≤ z*y := mul_le_mul_of_nonneg_left hs hz

/-- The graph energy determines a continuous linear weak solution operator. -/
theorem n6BKWeakInverse {G H E : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : G →L[ℝ] H) (D : G →L[ℝ] E) (c : ℝ) (M : ℕ)
    (hc : 0 < c) (hM : 0 < M)
    (graph : ∀ v, ‖v‖^2 = ‖j v‖^2 + ‖D v‖^2)
    (lower : ∀ v, c * (M : ℝ) * ‖j v‖^2 ≤ ‖D v‖^2) :
    ∃ S : H →L[ℝ] G, ∀ f : H,
      (∀ w, ⟪D (S f), D w⟫_ℝ = ⟪f, j w⟫_ℝ) ∧
      (∀ v, (∀ w, ⟪D v, D w⟫_ℝ = ⟪f, j w⟫_ℝ) → v = S f) ∧
      Real.sqrt (c * (M : ℝ)) * ‖D (S f)‖ ≤ ‖f‖ := by
  let a := c * (M : ℝ)
  have ha : 0 < a := by unfold a; positivity
  let ip : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let B : G →L[ℝ] G →L[ℝ] ℝ := ((ip.comp D).flip.comp D).flip
  have coeB : IsCoercive B := by
    refine ⟨a / (1+a), by positivity, ?_⟩
    intro v
    change a / (1+a) * ‖v‖ * ‖v‖ ≤ ⟪D v, D v⟫_ℝ
    rw [real_inner_self_eq_norm_sq, mul_assoc, ← sq, graph, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 1+a)).mpr
    linarith only [show a * ‖j v‖^2 ≤ ‖D v‖^2 from lower v]
  let rhs : H →L[ℝ] G →L[ℝ] ℝ := ((innerSLFlip ℝ (E := H)).comp j).flip
  let riesz : StrongDual ℝ G →L[ℝ] G :=
    (toDual ℝ G).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R := riesz.comp rhs
  have hR (f : H) (w : G) : ⟪R f, w⟫_ℝ = ⟪f, j w⟫_ℝ := by
    change ⟪(toDual ℝ G).symm (rhs f), w⟫_ℝ = _
    exact toDual_symm_apply (𝕜 := ℝ) (x := w) (y := rhs f)
  let T := coeB.continuousLinearEquivOfBilin
  let S : H →L[ℝ] G := T.symm.toContinuousLinearMap.comp R
  refine ⟨S, fun f => ?_⟩
  have eq (w : G) : ⟪D (S f), D w⟫_ℝ = ⟪f, j w⟫_ℝ := by
    change B (S f) w = _
    rw [← coeB.continuousLinearEquivOfBilin_apply]
    change ⟪T (T.symm (R f)), w⟫_ℝ = _
    rw [T.apply_symm_apply, hR]
  refine ⟨eq, ?_, ?_⟩
  · intro v hv
    have ht : R f = T v := coeB.unique_continuousLinearEquivOfBilin
      (fun w => (hR f w).trans (hv w).symm)
    change v = T.symm (R f)
    rw [ht, T.symm_apply_apply]
  · refine n6BKEnergy ha (norm_nonneg (j (S f))) (norm_nonneg _) (norm_nonneg _)
      (lower (S f)) ?_
    rw [← real_inner_self_eq_norm_sq, eq]
    exact real_inner_le_norm _ _

#print axioms n6BKWeakInverse
end Q484.Projection
