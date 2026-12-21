import JACNSevenPaper

namespace Q484.Curve

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [CharZero K]

set_option maxHeartbeats 800000 in
theorem n7_same_derivation_common_kernels
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) (φ : K →+* L)
    {V : Type*} [AddCommGroup V] [Module F V]
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    {σ τ : Type*} (left : σ → Module.Dual F V) (right : τ → Module.Dual F V) :
    (∀ w : Module.Dual F V, φ (pull w D) = 0 ↔ pull w = 0) ∧
    ({w : Module.Dual F V | φ (pull w D) = 0} = ↑(LinearMap.ker pull)) ∧
    (((∀ s, φ (pull (left s) D) = 0) ∧ (∀ q, φ (pull (right q) D) = 0)) ↔
      ((∀ s, pull (left s) = 0) ∧ (∀ q, pull (right q) = 0))) := by
  have hi := n7_dual_eval_injective (K := K) (V := Derivation F K K) (n7_chart_derivation_finrank (F := F) (K := K) t ht h D hd)
    D (n7_normalized_derivation_ne_zero D t hd)
  have hz (w : Module.Dual F V) : φ (pull w D) = 0 ↔ pull w = 0 := by
    constructor
    · intro hw
      apply hi
      apply φ.injective
      exact hw.trans (map_zero φ).symm
    · intro hw
      rw [hw]
      exact map_zero φ
  refine ⟨hz, ?_, ?_⟩
  · ext w
    exact hz w
  · simp only [hz]

end Q484.Curve

namespace Q484.Curve
theorem n7_split_joint_kernel
    {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [CharZero K]
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) (φ : K →+* L)
    {V : Type*} [AddCommGroup V] [Module F V]
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    {σ τ W : Type*} (left : σ → W → Module.Dual F V)
    (right : τ → W → Module.Dual F V) :
    {w | ∀ s, φ (pull (left s w) D) = 0} ∩ {w | ∀ q, φ (pull (right q w) D) = 0} =
    {w | ∀ s, pull (left s w) = 0} ∩ {w | ∀ q, pull (right q w) = 0} := by
  ext w
  exact (n7_same_derivation_common_kernels t ht h D hd φ pull
    (fun s => left s w) (fun q => right q w)).2.2
end Q484.Curve
