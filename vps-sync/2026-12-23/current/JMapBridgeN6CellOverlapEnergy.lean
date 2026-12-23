import JMapBridgeN6LpEnergyRepresentative
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Q484.PackSeven
open MeasureTheory Filter
open scoped Classical

/- N6Kodaira 在 n6MomentCellJet 的 reps 局部估计求和时，沿用原 μ、Jlp，
以采样邻域代 B、实际重数上界代 N，由几何覆盖给出 hB 与 overlap。
这里控制邻域总能量，growth、逐片代表和 det 的几何输入及尺度仍待原构造。 -/
theorem n6CellOverlapEnergy {X U α : Type*} [MeasurableSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype α]
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (B : α → Set X) (hB : ∀ i, MeasurableSet (B i)) (N : ℕ)
    (overlap : ∀ᵐ x ∂μ, (Finset.univ.filter (fun i => x ∈ B i)).card ≤ N) :
    ∀ u : U, (∑ i, ∫ x in B i, ‖Jlp u x‖ ^ 2 ∂μ) ≤ (N : ℝ) * ‖u‖ ^ 2 := by
  intro u
  let F := fun x : X => ‖Jlp u x‖ ^ 2
  let G := fun i => (B i).indicator F
  obtain ⟨hf, pos, energy, _⟩ := n6LpEnergyRepresentative Jlp u (Jlp u)
    ⟨Lp.memLp (Jlp u), Filter.EventuallyEq.rfl⟩
  have hg (i) : Integrable (G i) μ := hf.indicator (hB i)
  have major : ∀ᵐ x ∂μ, (∑ i, G i x) ≤ (N : ℝ) * F x := by
    filter_upwards [overlap] with x hx
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => x ∈ B i), F x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : x ∈ B i <;> simp [G, hi]
      _ = ((Finset.univ.filter (fun i => x ∈ B i)).card : ℝ) * F x := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (pos x)
  calc
    _ = ∑ i, ∫ x, G i x ∂μ :=
      Finset.sum_congr rfl fun i _ => (integral_indicator (hB i)).symm
    _ = ∫ x, ∑ i, G i x ∂μ := (integral_finsetSum _ fun i _ => hg i).symm
    _ ≤ ∫ x, (N : ℝ) * F x ∂μ :=
      integral_mono_ae (integrable_finsetSum _ fun i _ => hg i) (hf.const_mul _) major
    _ = _ := by rw [integral_const_mul]; unfold F; rw [energy]

#print axioms n6CellOverlapEnergy
end Q484.PackSeven
