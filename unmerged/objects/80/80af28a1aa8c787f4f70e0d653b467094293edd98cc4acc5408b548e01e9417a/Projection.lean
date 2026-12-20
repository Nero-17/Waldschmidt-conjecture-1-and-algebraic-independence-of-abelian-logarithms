import Mathlib
open scoped RealInnerProductSpace
open Module
noncomputable section
namespace Q484.Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def proj (x : E) : E →ₗ[ℝ] E :=
  LinearMap.id - ((‖x‖ ^ 2)⁻¹ • (innerₗ E x)).smulRight x

lemma proj_apply (x y : E) :
    proj x y = y - (⟪x,y⟫ / ‖x‖ ^ 2) • x := by
  simp [proj, div_eq_mul_inv,mul_comm]

lemma perp {x : E} (hx : x ≠ 0) (y : E) :
    ⟪x,proj x y⟫ = 0 := by
  rw [proj_apply, inner_sub_right, real_inner_smul_right,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),sub_self]

def FiniteBalls (L : Submodule ℤ E) :=
  ∀ R : ℝ, {y : E | y ∈ L ∧ ‖y‖ ≤ R}.Finite

lemma shortest {L : Submodule ℤ E} (hf : FiniteBalls L) (h : L ≠ ⊥) :
    ∃ x ∈ L, x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  classical
  have hs := 
    ((hf ‖z‖).subset (show {y : E | (y ∈ L ∧ ‖y‖ ≤ ‖z‖) ∧ y ≠ 0} ⊆ _ from fun _ hy => hy.1))
  obtain ⟨x,hxm,hmin⟩ := hs.toFinset.exists_min_image (fun y => ‖y‖)
      ⟨z,hs.mem_toFinset.mpr ⟨⟨hz,le_rfl⟩,hne⟩⟩
  obtain ⟨⟨hx,hxz⟩,hx0⟩ := hs.mem_toFinset.mp hxm
  refine ⟨x,hx,hx0,fun y hy hy0 => ?_⟩
  by_cases H : ‖y‖ ≤ ‖z‖
  · exact hmin y (hs.mem_toFinset.mpr ⟨⟨hy,H⟩,hy0⟩)
  exact hxz.trans (le_of_not_ge H)

lemma reduce {L : Submodule ℤ E} {x : E} (hx : x ∈ L) (hx0 : x ≠ 0)
    (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖) {y : E} (hy : y ∈ L) :
    ∃ k : ℤ, ‖y - k • x‖ ≤ (2 / Real.sqrt 3) * ‖proj x y‖ := by
  let a := ⟪x,y⟫ / ‖x‖ ^ 2
  refine ⟨round a,?_⟩
  by_cases h : y - round a • x = 0
  · rw [h,norm_zero]; positivity
  have hb := hm _ (L.sub_mem hy (L.smul_mem _ hx)) h
  have he : y - round a • x = proj x y + (a - (round a : ℝ)) • x := by
    rw [proj_apply,sub_smul,Int.cast_smul_eq_zsmul]
    unfold a
    abel
  have H : ‖y - round a • x‖ ^ 2 = ‖proj x y‖ ^ 2 + (|a - (round a : ℝ)| * ‖x‖)^2 := by
    rw [he,norm_add_sq_real,real_inner_smul_right,real_inner_comm,perp hx0,
      norm_smul,Real.norm_eq_abs]
    ring
  have hu := mul_le_mul_of_nonneg_right (abs_sub_round a) (norm_nonneg x)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)]
  nlinarith [pow_le_pow_left₀ (by positivity) hu 2,pow_le_pow_left₀ (norm_nonneg x) hb 2]

lemma self {x : E} (hx : x ≠ 0) : proj x x = 0 := by
  rw [proj_apply, real_inner_self_eq_norm_sq,div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),one_smul,sub_self]

lemma lift {L : Submodule ℤ E} {x : E} (hx : x ∈ L) (hx0 : x ≠ 0)
    (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖) {z : E}
    (hz : z ∈ L.map ((proj x).restrictScalars ℤ)) :
    ∃ w ∈ L, proj x w = z ∧ ‖w‖ ≤ (2 / Real.sqrt 3) * ‖z‖ := by
  obtain ⟨y,hy,rfl⟩ := hz
  obtain ⟨k,hk⟩ := reduce hx hx0 hm hy
  refine ⟨_,L.sub_mem hy (L.smul_mem k hx),?_,hk⟩
  change proj x (y - k • x) = proj x y
  rw [map_sub,map_zsmul,self hx0,smul_zero,sub_zero]

lemma finite_proj {L : Submodule ℤ E} {x : E} (hf : FiniteBalls L) (hx : x ∈ L) (hx0 : x ≠ 0)
    (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖) :
    FiniteBalls (L.map ((proj x).restrictScalars ℤ)) := by
  intro R
  apply ((hf ((2 / Real.sqrt 3) * R)).image (proj x)).subset
  rintro z ⟨hz,hr⟩
  obtain ⟨w,hw,he,hl⟩ := lift hx hx0 hm hz
  exact ⟨w,⟨hw,hl.trans (mul_le_mul_of_nonneg_left hr (by positivity))⟩,he⟩

lemma drop [FiniteDimensional ℝ E] {L : Submodule ℤ E} {x : E} (hx : x ∈ L) (hx0 : x ≠ 0) :
    finrank ℝ (Submodule.span ℝ (L.map ((proj x).restrictScalars ℤ) : Set E)) <
    finrank ℝ (Submodule.span ℝ (L : Set E)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change proj x y ∈ Submodule.span ℝ (L : Set E)
    rw [proj_apply]
    exact Submodule.sub_mem _ (Submodule.subset_span hy)
      (Submodule.smul_mem _ _ (Submodule.subset_span hx))
  · intro h
    have he : Submodule.span ℝ (L.map ((proj x).restrictScalars ℤ) : Set E) ≤
        LinearMap.ker (innerₗ E x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact perp hx0 y
    have hz : ⟪x,x⟫ = 0 := he (h (Submodule.subset_span hx))
    exact hx0 (inner_self_eq_zero.mp hz)

end Q484.Projection

