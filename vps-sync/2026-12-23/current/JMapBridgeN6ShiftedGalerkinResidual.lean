import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira 在 N6WeakHarmonicJet 的 shifted 调用前，以实际核心嵌入、
   移位前的算子及能量非负性代入 ι、L、pos，以实际离散空间代入 V。
   残差正交只消去 ι V 上的分量。仍须由离散误差估计控制正交补上的
   y - (ι w + L w) 以取得收缩，并以真实一阶弱核和截面给出 first、sections。 -/
theorem n6ShiftedGalerkinResidual
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ι : E →ₗᵢ[ℝ] U) (L : E →ₗ[ℝ] U) (pos : ∀ v, 0 ≤ ⟪ι v, L v⟫_ℝ)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (y : U) :
    (∃! w : V, ∀ v : V, ⟪y - (ι w + L w), ι v⟫_ℝ = 0) ∧
    ∀ w : V, (∀ v : V, ⟪y - (ι w + L w), ι v⟫_ℝ = 0) → ‖ι w‖ ≤ ‖y‖ := by
  let test : U →ₗ[ℝ] Module.Dual ℝ V :=
    ((innerₗ U).comp (ι.toLinearMap.comp V.subtype)).flip
  have ev (z : U) (v : V) : test z v = ⟪z, ι v⟫_ℝ := by
    change ⟪ι v, z⟫_ℝ = _
    exact real_inner_comm _ _
  let A : V →ₗ[ℝ] Module.Dual ℝ V :=
    test.comp ((ι.toLinearMap + L).comp V.subtype)
  have equiv (z : U) (w : V) :
      (∀ v : V, ⟪z - (ι w + L w), ι v⟫_ℝ = 0) ↔ A w = test z := by
    change _ ↔ test (ι w + L w) = test z
    constructor
    · intro h
      apply LinearMap.ext
      intro v
      rw [ev, ev]
      exact (sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans (h v))).symm
    · intro h v
      rw [inner_sub_left, ← ev, ← ev, h, sub_self]
  have estimate (z : U) (w : V) (h : A w = test z) : ‖ι w‖ ≤ ‖z‖ := by
    have hw := (equiv z w).mpr h w
    rw [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm (ι w) (L w)] at hw
    by_contra! bad
    have hp := mul_lt_mul_of_pos_right bad ((norm_nonneg z).trans_lt bad)
    nlinarith only [hp, hw, pos w, real_inner_le_norm z (ι w)]
  have inj : Function.Injective A := by
    intro v w hvw
    have hz : A (v - w) = test 0 := by rw [map_sub, hvw, sub_self, map_zero]
    have h := estimate 0 (v - w) hz
    rw [norm_zero, ι.norm_map] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have dim : Module.finrank ℝ V = Module.finrank ℝ (Module.Dual ℝ V) :=
    Subspace.dual_finrank_eq.symm
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨w,hw⟩ := surj (test y)
  exact ⟨⟨w,(equiv y w).mpr hw,fun v hv => inj (((equiv y v).mp hv).trans hw.symm)⟩,
    fun v hv => estimate y v ((equiv y v).mp hv)⟩

#print axioms n6ShiftedGalerkinResidual
end Q484.PackSeven
