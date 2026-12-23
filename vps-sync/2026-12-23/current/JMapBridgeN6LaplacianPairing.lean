import JMapBridgeN6CoreAdjointPairing
import JMapBridgeN6CoreGraphClosure

namespace Q484.PackSeven
open Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira, direct weak harmonic correction. Use the Dc, Ac, ιH, ιU
and adj of n6DirectSpectralJet on the core of n6DirectCorrectionJet.
Apply the last implication to a core lift of the weak harmonic residual.
The actual geometric adjoint, core lift and weak vanishing on all tests
remain to be supplied. No eigenbasis or eigenvalue growth is used here. -/
theorem n6LaplacianPairing {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ) :
    ∃ (d : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] U),
      (∀ u, d u = n6CoreForm ιH (fun i => D i u)) ∧
      (∀ u, L u = ιU (∑ i, A i (D i u))) ∧
      (∀ u v, ⟪d u, d v⟫_ℝ = ⟪ιU u, L v⟫_ℝ) ∧
      ∀ u, (∀ v, ⟪ιU u, L v⟫_ℝ = 0) → ∀ i, D i u = 0 := by
  let d := (n6GraphFormMap ιH).comp (LinearMap.pi D)
  let L : E →ₗ[ℝ] U := ιU.toLinearMap.comp (∑ i, (A i).comp (D i))
  have hL (u : E) : L u = ιU (∑ i, A i (D i u)) := by
    simp only [L, LinearMap.comp_apply, LinearMap.sum_apply, LinearIsometry.coe_toLinearMap]
  have pair (u v : E) : ⟪d u, d v⟫_ℝ = ⟪ιU u, L v⟫_ℝ := by
    rw [hL v]
    calc
      _ = ⟪d v, d u⟫_ℝ := real_inner_comm _ _
      _ = ⟪n6CoreAdj A ιU (fun i => D i v), ιU u⟫_ℝ :=
        (n6CoreAdjointPairing D A ιH ιU adj (fun i => D i v) u).symm
      _ = _ := real_inner_comm _ _
  refine ⟨d, L, fun _ => rfl, hL, pair, ?_⟩
  intro u weak i
  have zero : d u = 0 := inner_self_eq_zero.mp ((pair u u).trans (weak u))
  have h : ιH (WithLp.toLp 2 (fun j => D j u)) =
      ιH (WithLp.toLp 2 (0 : I → E)) := by
    rw [WithLp.toLp_zero, map_zero]
    exact zero
  exact congrFun (WithLp.toLp_injective 2 (ιH.injective h)) i

#print axioms n6LaplacianPairing
end Q484.PackSeven
