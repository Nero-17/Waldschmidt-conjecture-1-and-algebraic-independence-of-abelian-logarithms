import JMapBridgeN6SymmetricSmoothingDual
import JMapBridgeN6CoreAdjointPairing
import JMapBridgeN6AdjointCommutatorBound
import JMapBridgeN6SmoothingPreserveAlt

namespace Q484.PackSeven
open Q484.Projection Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 3000000

/- N6Kodaira 在 n6RegularizedJetOperator 的 dual、preserves、hε、decay、
defect 位调用 n6ComponentSmoothingEstimate。实际核心须给出嵌入稠密性和
分部积分 adj；同一平滑核须落实 repr、symm、actU、component，计算
交换子 hC，给出混合对称及逐项衰减。逼近和连续性仍待原几何消去。 -/
theorem n6ComponentSmoothingEstimate {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)
    (denseH : DenseRange ιH) (denseU : DenseRange ιU)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (R : ℕ → H → I → E) (T : ℕ → H →L[ℝ] H) (B : ℕ → U →L[ℝ] U)
    (repr : ∀ k y, T k y = n6CoreForm ιH (R k y))
    (Q : ℕ → E →ₗ[ℝ] E)
    (symm : ∀ k x y, ⟪Q k x, y⟫_ℝ = ⟪x, Q k y⟫_ℝ)
    (actU : ∀ k x, B k (ιU x) = ιU (Q k x))
    (component : ∀ k (v : I → E) i, R k (n6CoreForm ιH v) i = Q k (v i))
    (C : ℕ → I → E → E)
    (hC : ∀ k i u, C k i u = D i (Q k u) - Q k (D i u))
    (mixed : ∀ k (v : I → E), (∀ i j, D i (v j) = D j (v i)) →
      ∀ i j, C k i (v j) = C k j (v i))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (decay : Tendsto δ atTop (𝓝 0))
    (bound : ∀ k u i, ‖C k i u‖ ≤ δ k * ‖u‖) :
    (∀ k z u, ⟪B k z, ιU u⟫_ℝ = ⟪z, ιU (Q k u)⟫_ℝ) ∧
    (∀ k (v : I → E), n6CoreAlt D ιW v = 0 →
      n6CoreAlt D ιW (R k (n6CoreForm ιH v)) = 0) ∧
    ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ y ∈ n6GraphK D ιH ιW, ∀ k u,
        |⟪n6CoreAdj A ιU (R k y), ιU u⟫_ℝ -
          ⟪y, n6CoreForm ιH (fun i => D i (Q k u))⟫_ℝ| ≤ ε k * ‖y‖ * ‖ιU u‖ := by
  have actH : ∀ k v, T k (n6CoreForm ιH v) = n6CoreForm ιH (fun i => Q k (v i)) := by
    intro k v
    rw [repr]
    exact congrArg (n6CoreForm ιH) (funext (component k v))
  obtain ⟨dual, action⟩ := n6SymmetricSmoothingDual ιH ιU denseH denseU T B Q symm actU actH
  have comm : ∀ k i u, D i (Q k u) = Q k (D i u) + C k i u := by
    intro k i u
    rw [hC, add_comm, sub_add_cancel]
  have small : ∀ k u i, ‖Q k (D i u) - D i (Q k u)‖ ≤ δ k * ‖u‖ := by
    intro k u i
    rw [norm_sub_rev, ← hC]
    exact bound k u i
  obtain ⟨pos, lim, est⟩ := n6AdjointCommutatorBound D ιH ιU T (fun k u => Q k u)
    δ hδ decay (fun k u => action k (fun i => D i u)) small
  refine ⟨dual, n6SmoothingPreserveAlt D ιH ιW R Q C component comm mixed,
    fun k => Real.sqrt (Fintype.card I : ℝ) * δ k, pos, lim, ?_⟩
  intro y _ k u
  exact n6SmoothedAdjointDefect D A ιH ιU adj R T repr (fun k x => Q k x)
    (fun j => Real.sqrt (Fintype.card I : ℝ) * δ j) k u (est k u) y

#print axioms n6ComponentSmoothingEstimate
end Q484.PackSeven
