import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Q484.PackSeven
open MeasureTheory Filter
open scoped InnerProductSpace

/- N6Kodaira 的弱核采样先用 n6LpCellEnergyCover 把同一 J 的整体能量
   控制为各片能量之和。实际采样构造须给出 μ、等距嵌入 J、有限片族 A
   和可测性 hA、几乎处处覆盖 cover，再逐片代入局部估计。 -/
theorem n6LpCellEnergyCover {X U α : Type*} [MeasurableSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype α]
    (μ : Measure X) (J : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (A : α → Set X) (hA : ∀ i, MeasurableSet (A i))
    (cover : ∀ᵐ x ∂μ, ∃ i, x ∈ A i) :
    ∀ u : U, ‖u‖ ^ 2 ≤ ∑ i, ∫ x in A i, ‖J u x‖ ^ 2 ∂μ := by
  classical
  intro u
  let F := fun x : X => ‖J u x‖ ^ 2
  have mem := Lp.memLp (J u)
  have hf : Integrable F μ :=
    (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem
  have energy : (∫ x, F x ∂μ) = ‖u‖ ^ 2 := by
    calc
      _ = ∫ x, ⟪J u x, J u x⟫_ℝ ∂μ := by
        simp only [F,real_inner_self_eq_norm_sq]
      _ = ⟪J u, J u⟫_ℝ := rfl
      _ = ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq,J.norm_map]
  let G := fun i => (A i).indicator F
  have hg (i) : Integrable (G i) μ := hf.indicator (hA i)
  have major : ∀ᵐ x ∂μ, F x ≤ ∑ i, G i x := by
    filter_upwards [cover] with x hx
    obtain ⟨i,hi⟩ := hx
    have nonneg (j : α) (_ : j ∈ Finset.univ) : 0 ≤ G j x := by
      by_cases hj : x ∈ A j
      · rw [show G j x = F x from Set.indicator_of_mem hj F]
        exact sq_nonneg _
      · exact (Set.indicator_of_notMem hj F).ge
    calc
      F x = G i x := (Set.indicator_of_mem hi F).symm
      _ ≤ ∑ j, G j x := Finset.single_le_sum nonneg (Finset.mem_univ i)
  calc
    ‖u‖ ^ 2 = ∫ x, F x ∂μ := energy.symm
    _ ≤ ∫ x, ∑ i, G i x ∂μ :=
      integral_mono_ae hf (integrable_finsetSum _ fun i _ => hg i) major
    _ = ∑ i, ∫ x, G i x ∂μ := integral_finsetSum _ fun i _ => hg i
    _ = ∑ i, ∫ x in A i, ‖J u x‖ ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i _ => integral_indicator (hA i)

#print axioms n6LpCellEnergyCover
end Q484.PackSeven
