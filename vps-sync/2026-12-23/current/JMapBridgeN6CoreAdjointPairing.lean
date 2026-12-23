import JMapBridgeN6CoreTripleNorm
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Q484.Projection
open scoped InnerProductSpace

variable {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)

include adj

theorem n6CoreAdjointPairing (y : I → E) (u : E) :
    ⟪n6CoreAdj A ιU y, ιU u⟫_ℝ =
      ⟪n6CoreForm ιH y, n6CoreForm ιH (fun i => D i u)⟫_ℝ := by
  unfold n6CoreAdj n6CoreForm
  rw [ιU.inner_map_map, ιH.inner_map_map, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪A i (y i), u⟫_ℝ = ⟪y i, D i u⟫_ℝ
  exact (real_inner_comm u (A i (y i))).trans
    ((adj i u (y i)).symm.trans (real_inner_comm (y i) (D i u)))

variable [CompleteSpace H] (Rsm : ℕ → H → I → E) (Tsm : ℕ → H →L[ℝ] H)
    (repr : ∀ k y, Tsm k y = n6CoreForm ιH (Rsm k y))
include repr

theorem n6SmoothedAdjointPairing (k : ℕ) (y : H) (u : E) :
    ⟪n6CoreAdj A ιU (Rsm k y), ιU u⟫_ℝ =
      ⟪y, ContinuousLinearMap.adjoint (Tsm k) (n6CoreForm ιH (fun i => D i u))⟫_ℝ := by
  rw [n6CoreAdjointPairing D A ιH ιU adj, ← repr k y,
    ContinuousLinearMap.adjoint_inner_right]

/- N6Kodaira 在 n6RegularizedJetOperator 的 defect 调用位对每个图核中的 y
   使用 n6SmoothedAdjointDefect。核心分部积分给出 adj，实际平滑表示给出 repr。
   仍需由同一平滑族的交换子估计消去 bound，并由原对偶构造给出 Q 和 ε 的衰减。 -/
theorem n6SmoothedAdjointDefect (Q : ℕ → E → E) (ε : ℕ → ℝ)
    (k : ℕ) (u : E)
    (bound : ‖ContinuousLinearMap.adjoint (Tsm k) (n6CoreForm ιH (fun i => D i u)) -
      n6CoreForm ιH (fun i => D i (Q k u))‖ ≤ ε k * ‖ιU u‖) (y : H) :
    |⟪n6CoreAdj A ιU (Rsm k y), ιU u⟫_ℝ -
      ⟪y, n6CoreForm ιH (fun i => D i (Q k u))⟫_ℝ| ≤ ε k * ‖y‖ * ‖ιU u‖ := by
  rw [n6SmoothedAdjointPairing D A ιH ιU adj Rsm Tsm repr, ← inner_sub_right]
  exact (abs_real_inner_le_norm y _).trans
    ((mul_le_mul_of_nonneg_left bound (norm_nonneg y)).trans_eq (by ring))

#print axioms n6CoreAdjointPairing
#print axioms n6SmoothedAdjointPairing
#print axioms n6SmoothedAdjointDefect
end Q484.Projection
