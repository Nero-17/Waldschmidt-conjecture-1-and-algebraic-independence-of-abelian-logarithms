import JMapBridgeN6ShiftedGalerkinResidual
import JMapBridgeN6GalerkinLeakage
import JMapBridgeN6ShiftedContraction

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira 在 N6WeakHarmonicJet 的 shifted 调用位取第二项，代入原 ιU
   和 L v = ιU (∑ i, Ac i (Dc i v))。实际离散化须提供含输入的有限维空间和
   同一 q 的泄漏估计，分部积分给出 pos。下证消去离散解及其残差收缩假设。 -/
theorem n6GalerkinShiftedLift {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (ι : E →ₗᵢ[ℝ] U) (L : E →ₗ[ℝ] U) (denseU : DenseRange ι)
    (pos : ∀ v, 0 ≤ ⟪ι v, L v⟫_ℝ)
    (q : ℝ) (hq : 0 ≤ q) (strict : q < 1)
    (spaces : ∀ x : E, ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ x ∈ V ∧
      ∀ w ∈ V, ∃ z ∈ V, ‖L w - ι z‖ ≤ q * ‖ι w‖) :
    DenseRange (fun v => ι v + L v) ∧
    ∀ x : U, (∀ v : E, ⟪x, ι v + L v⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ι v⟫_ℝ = ⟪ι u, ι v⟫_ℝ := by
  have approx (x : E) : ∃ w : E, ‖ι x - (ι w + L w)‖ ≤ q * ‖ι x‖ := by
    obtain ⟨V,hfin,hx,leak⟩ := spaces x
    letI : FiniteDimensional ℝ V := hfin
    obtain ⟨sol,contract⟩ := n6ShiftedGalerkinResidual ι L pos V (ι x)
    obtain ⟨w,orth,_⟩ := sol
    have best := Q484.Projection.n6GalerkinLeakage ι L V x w.val hx w.property
      (fun v hv => orth ⟨v,hv⟩)
    exact ⟨w.val,best.2 q hq (contract w orth) (leak w.val w.property)⟩
  obtain ⟨dense,zero⟩ := n6ShiftedContraction ι L denseU q hq strict approx
  refine ⟨dense,?_⟩
  intro x test
  refine ⟨0,?_⟩
  intro v
  rw [zero x test, map_zero]

#print axioms n6GalerkinShiftedLift
end Q484.PackSeven
