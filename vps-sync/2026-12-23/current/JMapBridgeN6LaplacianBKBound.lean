import JMapBridgeN6CoreTripleNorm

namespace Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira, TeX 842–881. At the direct weak harmonic correction step
   preceding N6DirectCorrectionJet, use the same smooth core Dc, Ac and
   isometries ιH, ιU as in N6DirectSpectralJet. Supply comm, adj, curvature
   and the positive geometric constants c, M from that core. This gives the
   gradient bound on the Laplacian range without eigenvectors or growth.
   The actual weak correction and identification of sections remain. -/
theorem n6LaplacianBKBound {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (Dc Ac : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (comm : ∀ i j u, Dc i (Dc j u) = Dc j (Dc i u))
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪Dc i u, v⟫_ℝ = ⟪u, Ac i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪Dc j (Ac i (y i)) - Ac i (Dc j (y i)), y j⟫_ℝ) :
    ∀ u : E, ‖n6CoreForm ιH (fun i => Dc i u)‖ ≤
      (Real.sqrt (c * (M : ℝ)))⁻¹ * ‖ιU (∑ i, Ac i (Dc i u))‖ := by
  intro u
  let y : I → E := fun i => Dc i u
  have lower := n6BKCommutator_lower Dc Ac adj y c M (curvature y)
  have alt : (∑ i, ∑ j, ‖Dc i (y j) - Dc j (y i)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    change ‖Dc i (Dc j u) - Dc j (Dc i u)‖ ^ 2 = 0
    rw [comm i j u, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [alt, mul_zero, add_zero] at lower
  have norms := n6CoreTripleNorm Dc Ac ιH ιU
    (LinearIsometry.id : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ]
      PiLp 2 (fun _ : I × I => E)) y
  have pos : 0 < c * (M : ℝ) := mul_pos hc (Nat.cast_pos.mpr hM)
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr pos),
    ← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt pos.le]
  change c * (M : ℝ) * ‖n6CoreForm ιH y‖ ^ 2 ≤ ‖n6CoreAdj Ac ιU y‖ ^ 2
  rw [norms.1, norms.2.1]
  exact lower

#print axioms n6LaplacianBKBound
end Q484.Projection
