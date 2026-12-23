import Mathlib

namespace Q484.Projection
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- N6Kodaira 第 842–881 行。以实际核心上的拉普拉斯算子代入 P，
由伴随配对给出 pos，由各有限核心块的稳定性给出 stable。 -/
theorem n6BlockShiftUnique (P : E →ₗ[ℝ] E) (pos : ∀ u, 0 ≤ ⟪P u, u⟫_ℝ)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (stable : ∀ u ∈ V, P u ∈ V) (v : E) (hv : v ∈ V) :
    ∃! w : V, (w : E) + P w = v := by
  let T : V →ₗ[ℝ] V := (V.subtype + P.comp V.subtype).codRestrict V
    (fun u => V.add_mem u.property (stable u u.property))
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hz : (w : E) + P w = 0 := congrArg (fun t : V => (t : E)) hw
    have pair : ⟪(w : E) + P w, (w : E)⟫_ℝ = 0 := by rw [hz, inner_zero_left]
    rw [inner_add_left, real_inner_self_eq_norm_sq] at pair
    apply Subtype.ext
    change (w : E) = 0
    apply norm_eq_zero.mp
    nlinarith [pos (w : E), norm_nonneg (w : E)]
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective inj (⟨v,hv⟩ : V)
  refine ⟨w, congrArg (fun t : V => (t : E)) hw, ?_⟩
  intro u hu
  apply inj
  rw [hw]
  exact Subtype.ext hu

/- 将稠密值域用于弱余项消去，再接 N6WeakLaplacianCorrection 和
N6DirectCorrectionJet 的采样。实际块族、并集稠密性和 N6BlockChartJet
所需的闭截面表示仍由主卡提供。 -/
theorem n6DenseBlockShiftSurjective (P : E →ₗ[ℝ] E)
    (pos : ∀ u, 0 ≤ ⟪P u, u⟫_ℝ) {J : Type*} (V : J → Submodule ℝ E)
    [∀ j, FiniteDimensional ℝ (V j)] (stable : ∀ j u, u ∈ V j → P u ∈ V j)
    (dense : Dense (⋃ j, (V j : Set E))) :
    DenseRange (fun w : E => w + P w) := by
  change Dense (Set.range (fun w : E => w + P w))
  refine Dense.mono ?_ dense
  intro v hv
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hv
  obtain ⟨w,hw,_⟩ := n6BlockShiftUnique P pos (V j) (stable j) v hj
  exact ⟨w,hw⟩

end Q484.Projection
