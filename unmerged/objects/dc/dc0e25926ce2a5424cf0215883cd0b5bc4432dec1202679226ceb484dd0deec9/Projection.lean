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
  obtain ⟨x,⟨⟨hx,hxz⟩,hx0⟩,hmin⟩ :=
    ((hf ‖z‖).inter_of_left {y | y ≠ 0}).exists_min_image (fun y => ‖y‖)
      ⟨z,⟨hz,le_rfl⟩,hne⟩
  refine ⟨x,hx,hx0,fun y hy hy0 => ?_⟩
  by_cases H : ‖y‖ ≤ ‖z‖
  · exact hmin y ⟨⟨hy,H⟩,hy0⟩
  exact hxz.trans (le_of_not_ge H)

