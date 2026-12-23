import Mathlib

namespace Q484.PackSeven

/- N6Kodaira 在 n6MomentCellJet 的 growth 位调用 n6FiniteBlockMoments。
父卡须取 P = ∑ i, (Ac i).comp (Dc i)，为每个生成元 v 提供包含它的
有限维不变块 V 和 hV。以 C = ‖v‖ 和该块返回的 R 实例化 growth。
原几何、尺度、生成族稠密性 gen、局部代表 reps 与采样行列式 det 仍须回填。 -/
theorem n6FiniteBlockMoments {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hV : ∀ v ∈ V, P v ∈ V) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ V, ∀ k : ℕ, ‖(P ^ k) v‖ ≤ ‖v‖ * R ^ k := by
  let T : V →L[ℝ] V := (P.restrict hV).toContinuousLinearMap
  have step (v : E) (hv : v ∈ V) : ‖P v‖ ≤ ‖T‖ * ‖v‖ :=
    T.le_opNorm ⟨v, hv⟩
  refine ⟨‖T‖, T.opNorm_nonneg, ?_⟩
  intro v hv k
  induction k generalizing v with
  | zero =>
    have one_v : (1 : E →ₗ[ℝ] E) v = v := rfl
    simp only [pow_zero, one_v, mul_one, le_refl]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ‖(P ^ k) (P v)‖ ≤ ‖v‖ * (‖T‖ ^ k * ‖T‖)
    calc
      _ ≤ ‖P v‖ * ‖T‖ ^ k := ih (P v) (hV v hv)
      _ ≤ (‖T‖ * ‖v‖) * ‖T‖ ^ k :=
        mul_le_mul_of_nonneg_right (step v hv) (pow_nonneg T.opNorm_nonneg _)
      _ = _ := by ring

#print axioms n6FiniteBlockMoments
end Q484.PackSeven
