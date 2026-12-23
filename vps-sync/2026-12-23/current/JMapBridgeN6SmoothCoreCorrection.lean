import JMapBridgeN6CoreMeanCorrection
import JMapBridgeN6CoreGraphClosure

namespace Q484.Projection
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)

/- N6Kodaira 854–859 在光滑截断修正处调用 n6SmoothCoreCorrection。
实际光滑核心和完备化须消去 E,H,U,W 与三个等距嵌入，真实导数和伴随
须落实 D,A、交换、伴随、曲率下界与联合图稠密。以原截断和同一 M
消去 u 及其导数平方和、全局范数界。进入 N6Mean 前仍须识别局部
代表、全纯性以及局部积分与这些范数的比较。 -/
theorem n6SmoothCoreCorrection [CompleteSpace H] [CompleteSpace U] [CompleteSpace W]
    (comm : ∀ i j u, D i (D j u) = D j (D i u))
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ)
    (dense : ∀ y ∈ n6GraphK D ιH ιW, ∀ z : U,
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun v : I → E =>
        (n6CoreForm ιH v,n6CoreAdj A ιU v,n6CoreAlt D ιW v))) :
    let S := n6GraphS D ιH ιU
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      ∀ (u : E) (A₀ B₀ G eta : ℝ), 0 ≤ A₀ → 0 ≤ G → 0 < eta →
      (∑ i, ‖D i u‖ ^ 2) ≤ (A₀ * eta⁻¹ * (2 * eta) ^ M * G) ^ 2 →
      ‖u‖ ≤ B₀ * G →
      let p := ιU u
      let F := n6CoreForm ιH (fun i => D i u)
      let v := T F
      let s := p - v
      let D₁ := ‖F‖
      let V := ‖v‖
      let U₀ := ‖p‖
      WithLp.toLp 2 (p,F) ∈ S ∧ WithLp.toLp 2 (v,F) ∈ S ∧ WithLp.toLp 2 (s,(0 : H)) ∈ S ∧
      ⟪v,s⟫_ℝ = 0 ∧ ‖s‖ ^ 2 + ‖v‖ ^ 2 = ‖p‖ ^ 2 ∧
      0 ≤ D₁ ∧ 0 ≤ V ∧ 0 ≤ U₀ ∧
      D₁ ≤ A₀ * eta⁻¹ * (2 * eta) ^ M * G ∧
      V ≤ (Real.sqrt (c * (M : ℝ)))⁻¹ * D₁ ∧ U₀ ≤ B₀ * G ∧
      ‖s‖ ≤ U₀ + V := by
  intro S
  obtain ⟨T,hzero,correct⟩ :=
    n6CoreMeanCorrection D A ιH ιU ιW comm c M hc hM adj curvature dense
  refine ⟨T,hzero,?_⟩
  intro u A₀ B₀ G eta hA hG heta hder hcut p F
  have hp : WithLp.toLp 2 (p,F) ∈ S := by
    refine Submodule.le_topologicalClosure (LinearMap.range (n6GraphPairMap D ιH ιU)) ?_
    exact ⟨u,rfl⟩
  have hF : ‖F‖ ≤ A₀ * eta⁻¹ * (2 * eta) ^ M * G := by
    refine le_of_sq_le_sq ?_ (by positivity)
    unfold F n6CoreForm
    rw [ιH.norm_map, PiLp.norm_sq_eq_of_L2]
    exact hder
  have hU : ‖p‖ ≤ B₀ * G := by
    unfold p
    rw [ιU.norm_map]
    exact hcut
  exact ⟨hp,correct p F hp A₀ B₀ G eta hF hU⟩

#print axioms n6SmoothCoreCorrection
end
end Q484.Projection
