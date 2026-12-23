import Mathlib

open scoped InnerProductSpace
open Filter Topology

namespace Q484.PackSeven

/- N6Kodaira，TeX 854–868。在 n6CompactSmoothingOperator 的 Q、symm 处
代入此有限秩候选。在 U 上取同一基的前 k 项投影作 Bsm，下面的嵌入公式
给出 actU。以实际光滑核心、完备化及其稠密嵌入替换 E,U,ι,dense。
仍须构造满足 he 的基 b 和核心代表 e，并在同一截断上构造各分量的平滑，
计算实际微分算子的交换子，验证混合对称和衰减估计。回接后重验。 -/
theorem n6BasisCoreTruncation
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (b : HilbertBasis ℕ ℝ U) (ι : E →ₗᵢ[ℝ] U) (_dense : DenseRange ι)
    (e : ℕ → E) (he : ∀ i, ι (e i) = b i) :
    ∃ Q : ℕ → E →ₗ[ℝ] E,
      (∀ k x, Q k x = ∑ i ∈ Finset.range k, b.repr (ι x) i • e i) ∧
      (∀ k x, ι (Q k x) = ∑ i ∈ Finset.range k, b.repr (ι x) i • b i) ∧
      (∀ k, FiniteDimensional ℝ (LinearMap.range (Q k))) ∧
      (∀ k x y, ⟪Q k x, y⟫_ℝ = ⟪x, Q k y⟫_ℝ) ∧
      (∀ k x, ‖Q k x‖ ≤ ‖x‖) ∧
      (∀ x, Tendsto (fun k => Q k x) atTop (𝓝 x)) := by
  classical
  let Q : ℕ → E →ₗ[ℝ] E := fun k =>
    { toFun := fun x => ∑ i ∈ Finset.range k, ⟪e i, x⟫_ℝ • e i
      map_add' := by
        intro x y
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply, real_inner_smul_right, mul_smul, Finset.smul_sum] }
  have formula (k : ℕ) (x : E) :
      Q k x = ∑ i ∈ Finset.range k, b.repr (ι x) i • e i := by
    change (∑ i ∈ Finset.range k, ⟪e i, x⟫_ℝ • e i) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.repr_apply_apply, ← he, ι.inner_map_map]
  have act (k : ℕ) (x : E) :
      ι (Q k x) = ∑ i ∈ Finset.range k, b.repr (ι x) i • b i := by
    rw [formula]
    simp only [map_sum, map_smul, he]
  refine ⟨Q, formula, act, ?_, ?_, ?_, ?_⟩
  · intro k
    let S := (Finset.range k).image e
    let V := Submodule.span ℝ (S : Set E)
    letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
    have inc : LinearMap.range (Q k) ≤ V := by
      rintro _ ⟨x, rfl⟩
      rw [formula]
      exact Submodule.sum_mem V fun i hi => V.smul_mem _ (Submodule.subset_span
        (show e i ∈ (S : Set E) from Finset.mem_image.mpr ⟨i,hi,rfl⟩))
    exact FiniteDimensional.of_injective (Submodule.inclusion inc)
      (Submodule.inclusion_injective inc)
  · intro k x y
    change ⟪∑ i ∈ Finset.range k, ⟪e i, x⟫_ℝ • e i, y⟫_ℝ =
      ⟪x, ∑ i ∈ Finset.range k, ⟪e i, y⟫_ℝ • e i⟫_ℝ
    rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (e i), mul_comm]
  · intro k x
    have h := b.orthonormal.sum_inner_products_le (s := Finset.range k) (ι x)
    have sq : ‖Q k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← ι.norm_map (Q k x), ← real_inner_self_eq_norm_sq, act,
        b.orthonormal.inner_sum, ← ι.norm_map x]
      simp only [Real.norm_eq_abs, sq_abs] at h
      simpa only [HilbertBasis.repr_apply_apply, RCLike.conj_to_real, pow_two] using h
    exact le_of_sq_le_sq sq (norm_nonneg _)
  · intro x
    apply ι.isometry.isEmbedding.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, act] using (b.hasSum_repr (ι x)).tendsto_sum_nat

#print axioms n6BasisCoreTruncation
end Q484.PackSeven
