import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira 核心幂矩稠密与弱核采样插值调用位。用 n6WeakHarmonicJet
同层实际光滑核心 E、导数 Dc、形式伴随 Ac 和积分分部公式替换 E、D、A、
adj。P 始终作用于核心。shifted、first、sections 仍须由实际正则性与
截面识别给出，本引理仅提供幂矩所需的对称非负算子。 -/
theorem n6CoreLaplacianSymmetry {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ) :
    let P : E →ₗ[ℝ] E := ∑ i, (A i).comp (D i)
    (∀ v, P v = ∑ i, A i (D i v)) ∧
    (∀ u v, ⟪u, P v⟫_ℝ = ∑ i, ⟪D i u, D i v⟫_ℝ) ∧
    P.IsSymmetric ∧ ∀ u, 0 ≤ ⟪u, P u⟫_ℝ := by
  intro P
  have point (v : E) : P v = ∑ i, A i (D i v) := by
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]
  have pair (u v : E) : ⟪u, P v⟫_ℝ = ∑ i, ⟪D i u, D i v⟫_ℝ := by
    rw [point, inner_sum]
    exact Finset.sum_congr rfl fun i _ => (adj i u (D i v)).symm
  refine ⟨point, pair, ?_, ?_⟩
  · intro u v
    calc
      ⟪P u, v⟫_ℝ = ⟪v, P u⟫_ℝ := real_inner_comm _ _
      _ = ∑ i, ⟪D i v, D i u⟫_ℝ := pair v u
      _ = ∑ i, ⟪D i u, D i v⟫_ℝ :=
        Finset.sum_congr rfl fun i _ => real_inner_comm _ _
      _ = ⟪u, P v⟫_ℝ := (pair u v).symm
  · intro u
    rw [pair]
    exact Finset.sum_nonneg fun i _ => by
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _

#print axioms n6CoreLaplacianSymmetry
end Q484.PackSeven
