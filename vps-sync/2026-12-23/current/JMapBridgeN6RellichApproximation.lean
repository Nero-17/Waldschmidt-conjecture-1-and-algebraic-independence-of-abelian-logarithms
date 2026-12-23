import Mathlib

namespace Q484.PackSeven
open Metric

/- N6Kodaira 在 TeX 842–881 的 Rellich 紧性调用处使用
n6RellichApproximation。以 n6RegularizedJetOperator 同一核心嵌入和导数
实例化 ι、D。父卡需给出实际局部有限维逼近的像空间、映射及误差界
以消去 approx；限制到所需核心子集只需验证两项单位界。 -/
set_option maxHeartbeats 2400000 in
theorem n6RellichApproximation
    {U E H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : E →ₗ[ℝ] H) (ι : E →ₗᵢ[ℝ] U)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (L : Submodule ℝ U) (F : E → U),
      FiniteDimensional ℝ L ∧ (∀ u, F u ∈ L) ∧
      ∀ u, ‖ι u - F u‖ ≤ ε * (‖u‖ + ‖D u‖)) :
    let S := ι '' {u : E | ‖u‖ ≤ 1 ∧ ‖D u‖ ≤ 1}
    IsCompact (closure S) ∧ (∀ T : Set U, T ⊆ S → IsCompact (closure T)) ∧
    ∀ A : Set E, (∀ u ∈ A, ‖u‖ ≤ 1 ∧ ‖D u‖ ≤ 1) → IsCompact (closure (ι '' A)) := by
  intro S
  have tb : TotallyBounded S := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨L,F,hfin,hL,herr⟩ := approx (ε / 4) (by positivity)
    letI : FiniteDimensional ℝ L := hfin
    letI : ProperSpace L := FiniteDimensional.proper ℝ L
    have compact : IsCompact ((fun y : L => (y : U)) '' closedBall (0 : L) (1 + ε / 2)) :=
      (isCompact_closedBall _ _).image continuous_subtype_val
    obtain ⟨t,ht,cover⟩ := Metric.totallyBounded_iff.mp compact.totallyBounded
      (ε / 2) (by positivity)
    refine ⟨t,ht,?_⟩
    rintro _ ⟨u,⟨hu,hd⟩,rfl⟩
    have near : dist (ι u) (F u) ≤ ε / 2 := by
      rw [dist_eq_norm]
      refine (herr u).trans ?_
      calc
        _ ≤ ε / 4 * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hu hd) (by positivity)
        _ = ε / 2 := by ring
    have inside : F u ∈ (fun y : L => (y : U)) '' closedBall (0 : L) (1 + ε / 2) := by
      refine ⟨⟨F u,hL u⟩,?_,rfl⟩
      rw [mem_closedBall, dist_zero_right]
      change ‖F u‖ ≤ 1 + ε / 2
      have h := dist_triangle (F u) (ι u) 0
      rw [dist_zero_right, dist_zero_right, dist_comm (F u), ι.norm_map] at h
      linarith
    obtain ⟨y,hy,hball⟩ := Set.mem_iUnion₂.mp (cover inside)
    refine Set.mem_iUnion₂.mpr ⟨y,hy,mem_ball.mpr ?_⟩
    exact (dist_triangle (ι u) (F u) y).trans_lt
      ((add_lt_add_of_le_of_lt near (mem_ball.mp hball)).trans_eq (add_halves ε))
  have sub (T : Set U) (h : T ⊆ S) : IsCompact (closure T) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(tb.subset h).closure,isClosed_closure.isComplete⟩
  refine ⟨sub S (Set.Subset.refl _),sub,?_⟩
  intro A hA
  exact sub _ (Set.image_mono (show A ⊆ {u : E | ‖u‖ ≤ 1 ∧ ‖D u‖ ≤ 1} from
    fun u hu => hA u hu))

#print axioms n6RellichApproximation
end Q484.PackSeven
