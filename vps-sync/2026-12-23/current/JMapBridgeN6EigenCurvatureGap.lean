import JMapSevenN6BKCommutator
import JMapBridgeN6CoreEigenEnergy

namespace Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira 854–859 直接谱修正的非零模估计。在 n6SpectralSmoothingOperator
同一层取实际光滑核心、导数 D、伴随 A、完备化嵌入 ιH 与 ιU，并由几何
计算消去 adj、comm、curvature 及 c、M。由实际谱分解提供 b、e、lam、
he、eigen。此处只用核心上导数交换，无需截断平滑交换子估计。 -/
theorem n6EigenCurvatureGap {I E H U J : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (comm : ∀ i j u, D i (D j u) = D j (D i u))
    (c : ℝ) (M : ℕ)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ)
    (b : HilbertBasis J ℝ U) (e : J → E) (lam : J → ℝ)
    (he : ∀ n, ιU (e n) = b n)
    (eigen : ∀ n, (∑ i, A i (D i (e n))) = lam n • e n) :
    ∀ n, lam n = 0 ∨ c * (M : ℝ) ≤ lam n := by
  obtain ⟨nonneg,_,_,energy⟩ := n6CoreEigenEnergy D A ιH ιU adj b e lam he eigen
  intro n
  rcases (nonneg n).eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  have unit : ‖e n‖ = 1 := by
    rw [← ιU.norm_map (e n),he n,b.orthonormal.1 n]
  have alt (i j : I) : D i (D j (e n)) - D j (D i (e n)) = 0 :=
    sub_eq_zero.mpr (comm i j (e n))
  have lower := n6BKCommutator_lower D A adj (fun i => D i (e n)) c M
    (curvature (fun i => D i (e n)))
  rw [(energy n).2,eigen n,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos h] at lower
  apply le_of_mul_le_mul_right _ h
  simpa [alt,pow_two] using lower

#print axioms n6EigenCurvatureGap
end Q484.Projection
