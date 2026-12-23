import JMapBridgeN6SmoothCoreCorrection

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

/- N6Kodaira 在 TeX 854–859 的光滑核心修正后调用 n6CoreMeanWitness。
父卡须以实际导数、伴随、完备化和等距嵌入落实 D,A,ιH,ιU,ιW 及 comm、
adj、curvature、dense。以截断截面落实 u、导数界、范数界和 hp；
以局部平凡化下的代表关系和核的正则性、代数化落实 Rep、subRep、
algebraize、Sec、value。N6Mean 使用同一 sec 与 vfun，仍须给出局部
全纯性及局部积分与 V 的比较。无需为任意 L² 元素指定点值。 -/
theorem n6CoreMeanWitness [CompleteSpace H] [CompleteSpace U] [CompleteSpace W]
    (comm : ∀ i j u, D i (D j u) = D j (D i u))
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ)
    (dense : ∀ y ∈ n6GraphK D ιH ιW, ∀ z : U,
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun v : I → E =>
        (n6CoreForm ιH v,n6CoreAdj A ιU v,n6CoreAlt D ιW v)))
    {X Sec : Type*} (Rep : U → (X → ℂ) → Prop) (value : Sec → X → ℂ)
    (subRep : ∀ (a b : U) (g h : X → ℂ), Rep a g → Rep b h →
      Rep (a - b) (fun x => g x - h x))
    (algebraize : ∀ s : U, WithLp.toLp 2 (s,(0 : H)) ∈ n6GraphS D ιH ιU →
      ∃ sec : Sec, Rep s (value sec)) :
    let S := n6GraphS D ιH ιU
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      ∀ (u : E) (A₀ B₀ G eta : ℝ), 0 ≤ A₀ → 0 ≤ G → 0 < eta →
      (∑ i, ‖D i u‖ ^ 2) ≤ (A₀ * eta⁻¹ * (2 * eta) ^ M * G) ^ 2 →
      ‖u‖ ≤ B₀ * G →
      ∀ cut f den : X → ℂ, Rep (ιU u) (fun x => cut x * f x * den x ^ M) →
      let p := ιU u
      let F := n6CoreForm ιH (fun i => D i u)
      let v := T F
      let s := p - v
      let D₁ := ‖F‖
      let V := ‖v‖
      let U₀ := ‖p‖
      ∃ (sec : Sec) (vfun : X → ℂ), Rep s (value sec) ∧ Rep v vfun ∧
      (∀ x, value sec x = cut x * f x * den x ^ M - vfun x) ∧
      WithLp.toLp 2 (p,F) ∈ S ∧ WithLp.toLp 2 (v,F) ∈ S ∧ WithLp.toLp 2 (s,(0 : H)) ∈ S ∧
      ⟪v,s⟫_ℝ = 0 ∧ ‖s‖ ^ 2 + ‖v‖ ^ 2 = ‖p‖ ^ 2 ∧
      0 ≤ D₁ ∧ 0 ≤ V ∧ 0 ≤ U₀ ∧
      D₁ ≤ A₀ * eta⁻¹ * (2 * eta) ^ M * G ∧
      V ≤ (Real.sqrt (c * (M : ℝ)))⁻¹ * D₁ ∧ U₀ ≤ B₀ * G ∧
      ‖s‖ ≤ U₀ + V := by
  intro S
  obtain ⟨T,hzero,correct⟩ :=
    n6SmoothCoreCorrection D A ιH ιU ιW comm c M hc hM adj curvature dense
  refine ⟨T,hzero,?_⟩
  intro u A₀ B₀ G eta hA hG heta hder hcut cut f den hp p F v s D₁ V U₀
  have bounds := correct u A₀ B₀ G eta hA hG heta hder hcut
  obtain ⟨sec,hs⟩ := algebraize s bounds.2.2.1
  let vfun := fun x => cut x * f x * den x ^ M - value sec x
  have hv : Rep (p - s) vfun :=
    subRep p s (fun x => cut x * f x * den x ^ M) (value sec) hp hs
  have heq : p - s = v := sub_sub_cancel p v
  rw [heq] at hv
  refine ⟨sec,vfun,hs,hv,?_,bounds⟩
  intro x
  exact (sub_sub_cancel (cut x * f x * den x ^ M) (value sec x)).symm

#print axioms n6CoreMeanWitness
end
end Q484.Projection
