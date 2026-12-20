import Q484.Unnumbered.StrongVarianceN6
import Q484.Unnumbered.StrongMinN6
import Q484.Unnumbered.VarianceN6

namespace Q484.Unnumbered
open Q484.Tensor Q484.Spectral

theorem weightedStepN6 {I Y : Type} [Fintype I] [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] (x : I → ℝ × ℝ) (z : ℝ × ℝ) (y : I → Y)
    (short : ∀ i j, dist (y i) (y j) ≤ cartesianLength (x i) (x j))
    (geo : ∀ u v : Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : Y, ∀ a : Y,
      dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2)
    (p : I → ℝ) (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    ∃ w : Y, ∑ i, p i * (dist w (y i) ^ 2 - cartesianLength z (x i) ^ 2) ≤ 0 := by
  let f := fun w : Y => ∑ i, p i * dist w (y i) ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (sq_nonneg _)
  have cv : ∀ u v (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w,
      f w ≤ (1-t)*f u + t*f v - t*(1-t)*dist u v ^ 2 := by
    intro u v t ht ht'
    obtain ⟨w, hw⟩ := geo u v t ht ht'
    refine ⟨w, ?_⟩
    calc
      f w ≤ ∑ i, p i * ((1-t)*dist u (y i) ^ 2 + t*dist v (y i) ^ 2 -
          t*(1-t)*dist u v ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw (y i)) (hn i)
      _ = _ := by
        unfold f
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hp, one_mul]
        simp only [Finset.mul_sum]
        congr 2 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  obtain ⟨b, hmin⟩ := strongMinN6 f hc hb (by
    intro u v
    obtain ⟨w, hw⟩ := cv u v (1/2) (by norm_num) (by norm_num)
    exact ⟨w, by linarith⟩)
  have hle : 2 * f b ≤ ∑ i, p i * (∑ j, p j * cartesianLength (x i) (x j) ^ 2) := by
    calc
      2 * f b = ∑ i, p i * (f b + dist b (y i) ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
        exact two_mul _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hn i)
        refine (strongVarianceN6 f b hmin cv (y i)).trans ?_
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (short i j) 2) (hn j)
  refine ⟨b, ?_⟩
  simp only [mul_sub, Finset.sum_sub_distrib]
  apply sub_nonpos.mpr
  change f b ≤ _
  linarith [varianceN6 x z p hp]

#print axioms weightedStepN6
end Q484.Unnumbered

