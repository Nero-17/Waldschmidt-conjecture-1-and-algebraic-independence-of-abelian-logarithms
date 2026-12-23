import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Filter
open scoped InnerProductSpace
namespace Q484.PackSeven

variable {X U : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] (J : U →ₗᵢ[ℝ] Lp ℂ 2 μ)

def n6LpRep (u : U) (f : X → ℂ) : Prop :=
  MemLp f 2 μ ∧ f =ᵐ[μ] (J u : X → ℂ)

theorem n6LpSubRep (a b : U) (g h : X → ℂ)
    (hg : n6LpRep J a g) (hh : n6LpRep J b h) :
    n6LpRep J (a - b) (fun x => g x - h x) := by
  refine ⟨hg.1.sub hh.1, ?_⟩
  rw [map_sub]
  filter_upwards [hg.2, hh.2, Lp.coeFn_sub (J a) (J b)] with x hx hy hs
  exact (congrArg₂ (fun u v : ℂ => u - v) hx hy).trans hs.symm

/- N6Mean 在 N6CoreGeometricOperator 的 subRep 处传入 n6LpSubRep J。
对同一 J 的 p、v 两个代表分别调用 n6LpEnergyRepresentative，
以 Gp、Gv 为对应的范数平方，用末项等式将 boundU、boundV 化为向量范数界。
原链仍须给出实际平凡化、测度 μ、等距嵌入 J、两项代表关系及图上密度识别。 -/
theorem n6LpEnergyRepresentative (u : U) (f : X → ℂ) (hf : n6LpRep J u f) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ (∀ x, 0 ≤ ‖f x‖ ^ 2) ∧
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 ∧ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖u‖ := by
  have he : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
    calc
      _ = ∫ x, ⟪J u x, J u x⟫_ℝ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf.2] with x hx
        change ‖f x‖ ^ 2 = ⟪J u x, J u x⟫_ℝ
        rw [hx, real_inner_self_eq_norm_sq]
      _ = ⟪J u, J u⟫_ℝ := rfl
      _ = ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, J.norm_map]
  exact ⟨(memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).mp hf.1,
    fun x => sq_nonneg _, he, by rw [he, Real.sqrt_sq (norm_nonneg _)]⟩

#print axioms n6LpSubRep
#print axioms n6LpEnergyRepresentative
end Q484.PackSeven
