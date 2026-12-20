import Q484.Unnumbered.MaxMinN6
import Q484.Unnumbered.SeparateN6
import Q484.Unnumbered.WeightedStepN6
import Q484.Unnumbered.PlaneExtensionN6

namespace Q484.Unnumbered
open Q484.Spectral

theorem catPlaneN6 {Y : Type} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    (geo : ∀ u v : Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : Y, ∀ a : Y,
      dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) :
    planeOnePoint Y := by
  intro I _ x y short z
  let f := fun w : Y => fun i : I => dist w (y i) ^ 2 - cartesianLength z (x i) ^ 2
  have hc : ∀ i, Continuous (fun w => f w i) := by intro i; unfold f; fun_prop
  have hb : ∀ i, BddBelow (Set.range fun w => f w i) := by
    intro i
    refine ⟨-(cartesianLength z (x i) ^ 2), ?_⟩
    rintro _ ⟨w,rfl⟩
    unfold f
    linarith [sq_nonneg (dist w (y i))]
  have hm : ∀ u v, ∃ w, ∀ i, f w i ≤ (f u i + f v i)/2 - dist u v ^ 2 / 4 := by
    intro u v
    obtain ⟨w,hw⟩ := geo u v (1/2) (by norm_num) (by norm_num)
    refine ⟨w, fun i => ?_⟩
    unfold f
    linarith [hw (y i)]
  have cv : ∀ u v (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w, ∀ i,
      f w i ≤ (1-t)*f u i + t*f v i := by
    intro u v t ht ht'
    obtain ⟨w,hw⟩ := geo u v t ht ht'
    refine ⟨w, fun i => ?_⟩
    unfold f
    linarith [hw (y i), mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (dist u v))]
  obtain ⟨w,hw⟩ := maxMinN6 f hc hb hm (separateN6 f cv (weightedStepN6 x z y short geo))
  refine ⟨w, fun i => ?_⟩
  rw [dist_comm, show cartesianLength (x i) z = cartesianLength z (x i) by
    unfold cartesianLength
    congr 1
    ring]
  have hh : dist w (y i) ^ 2 ≤ cartesianLength z (x i) ^ 2 := sub_nonpos.mp (hw i)
  have h0 : 0 ≤ cartesianLength z (x i) := Real.sqrt_nonneg _
  nlinarith [dist_nonneg (x := w) (y := y i)]

#print axioms catPlaneN6
end Q484.Unnumbered

namespace Q484.Unnumbered
open Q484.Spectral

theorem catExtensionN6 (T : ImageTarget) [MetricSpace T.Y] [CompleteSpace T.Y] [Nonempty T.Y]
    (metric : ∀ u v, T.dist u v = dist u v)
    (geo : ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
      dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) :
    T.extension :=
  (planeExtensionN6 T metric (catPlaneN6 geo)).extension

#print axioms catExtensionN6
end Q484.Unnumbered
