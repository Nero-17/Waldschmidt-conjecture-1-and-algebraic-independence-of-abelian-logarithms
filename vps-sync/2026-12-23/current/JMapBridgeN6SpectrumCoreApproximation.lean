import JMapBridgeN6CoreEigenEnergy
import JMapBridgeN6CoreGraphClosure
import JMapBridgeN6EigenEnergyBessel
import JMapBridgeN6GraphEnergyTail

namespace Q484.PackSeven
open Filter Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira 在 n6CompactSmoothingOperator 的 approx 调用位代入本结论。
   实际核心提供 D、A、两等距嵌入和 adj，谱构造提供 b、e、he、eigen、
   growth。下证从同一谱推出非负性、可和性和能量界。 -/
theorem n6SpectrumCoreApproximation {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (b : HilbertBasis ℕ ℝ U) (e : ℕ → E) (lam : ℕ → ℝ)
    (he : ∀ n, ιU (e n) = b n)
    (eigen : ∀ n, (∑ i, A i (D i (e n))) = lam n • e n)
    (growth : Tendsto lam atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∃ (L : Submodule ℝ U) (F : E → U),
      FiniteDimensional ℝ L ∧ (∀ u, F u ∈ L) ∧
      ∀ u, ‖ιU u - F u‖ ≤ ε * (‖u‖ + ‖n6CoreForm ιH (fun i => D i u)‖) := by
  let d : E →ₗ[ℝ] H := (n6GraphFormMap ιH).comp (LinearMap.pi D)
  obtain ⟨nonneg,energy,_,_⟩ :=
    Q484.Projection.n6CoreEigenEnergy D A ιH ιU adj b e lam he eigen
  have est := n6EigenEnergyBessel d ιU b e he lam nonneg energy
  refine (n6GraphEnergyTail d ιU b lam nonneg growth 1 (fun u => (est u).1) ?_).2
  intro u
  rw [one_mul]
  exact (est u).2.trans (pow_le_pow_left₀ (norm_nonneg (d u))
    (le_add_of_nonneg_left (norm_nonneg u)) 2)

#print axioms n6SpectrumCoreApproximation
end Q484.PackSeven
