import Mathlib

open MeasureTheory Metric Set Real
namespace Q484.Projection
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {g : ℕ}
local notation "V" => (Fin g → ℂ)

private theorem n6RotationIntegral (x : V) (r : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (G : V → ℂ) :
    (∫ y in closedBall x r, G (x + z • (y - x))) = ∫ y in closedBall x r, G y := by
  let u : Circle := ⟨z,show z ∈ sphere (0 : ℂ) 1 by simpa [mem_sphere] using hz⟩
  have rot : MeasurePreserving (fun y : V => z • y) := by
    exact volume_preserving_pi (α' := fun _ : Fin g => ℂ) (β' := fun _ : Fin g => ℂ)
      (f := fun _ => (rotation u : ℂ → ℂ)) (fun _ => (rotation u).measurePreserving)
  have sub : MeasurePreserving (fun y : V => y - x) := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure V) (-x)
  let T : V → V := fun y => x + z • (y - x)
  have mp : MeasurePreserving T :=
    (measurePreserving_add_left volume x).comp (rot.comp sub)
  have inj : Function.Injective T := by
    intro y w h
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    change x + z • (y - x) = x + z • (w - x) at h
    have e : y - x = w - x := smul_right_injective V hn (add_left_cancel h)
    simpa only [sub_add_cancel] using congrArg (fun a : V => a + x) e
  have emb : MeasurableEmbedding T :=
    (show Continuous T by unfold T; fun_prop).measurableEmbedding inj
  have pre : T ⁻¹' closedBall x r = closedBall x r := by
    ext y
    simp only [Set.mem_preimage,mem_closedBall,dist_eq_norm,T,add_sub_cancel_left,
      norm_smul,hz,one_mul]
  have eq := mp.setIntegral_preimage_emb emb G (closedBall x r)
  rw [pre] at eq
  exact eq

private theorem n6DiscMean (x : V) (r : ℝ) (G : V → ℂ)
    (hG : ∀ y ∈ closedBall x r, DifferentiableAt ℂ G y) :
    (∫ y in closedBall x r, G y) = volume.real (closedBall x r) • G x := by
  let D := closedBall x r
  let H := fun (z : ℂ) (y : V) => G (x + z • (y - x))
  have inside (z : ℂ) (hz : ‖z‖ ≤ 1) (y : V) (hy : y ∈ D) :
      x + z • (y - x) ∈ D := by
    change dist (x + z • (y - x)) x ≤ r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (by
      rw [← dist_eq_norm]; exact hy)
  have line (y : V) (hy : y ∈ D) : circleAverage (fun z => H z y) 0 1 = G x := by
    have diff (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) |(1 : ℝ)|) :
        DifferentiableAt ℂ (fun w => H w y) z := by
      have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
      exact (hG _ (inside z hn y hy)).comp z
        (show DifferentiableAt ℂ (fun w : ℂ => x + w • (y - x)) z by fun_prop)
    have mean : circleAverage (fun z => H z y) 0 1 = H 0 y :=
      circleAverage_of_differentiable_on_off_countable (s := ∅) countable_empty
        (fun z hz => (diff z hz).continuousAt.continuousWithinAt)
        (fun z hz => diff z (ball_subset_closedBall hz.1))
    simpa [H] using mean
  have fixed : circleAverage (fun z => ∫ y in D, H z y) 0 1 = ∫ y in D, G y := by
    apply circleAverage_const_on_circle
    intro z hz
    exact n6RotationIntegral x r z (by simpa [mem_sphere] using hz) G
  let f := fun (θ : ℝ) (y : V) => H (circleMap 0 1 θ) y
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc 0 (2 * π))).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    have cont : ContinuousOn (Function.uncurry f) (uIcc 0 (2 * π) ×ˢ D) := by
      intro p hp
      have hn : ‖circleMap 0 1 p.1‖ ≤ 1 := by simp [norm_circleMap_zero]
      have hc : Continuous (fun q : ℝ × V => x + circleMap 0 1 q.1 • (q.2 - x)) :=
        continuous_const.add (((continuous_circleMap 0 1).comp continuous_fst).smul
          (continuous_snd.sub continuous_const))
      exact ((hG _ (inside _ hn _ hp.2)).continuousAt.comp
        (f := fun q : ℝ × V => x + circleMap 0 1 q.1 • (q.2 - x)) (x := p)
        (hc.continuousAt (x := p))).continuousWithinAt
    exact (cont.integrableOn_compact (μ := volume.prod volume)
      (isCompact_uIcc.prod (isCompact_closedBall x r))).mono_set
        (Set.prod_mono uIoc_subset_uIcc (Set.Subset.refl D))
  calc
    (∫ y in closedBall x r, G y) = circleAverage (fun z => ∫ y in D, H z y) 0 1 := fixed.symm
    _ = ∫ y in D, circleAverage (fun z => H z y) 0 1 := by
      change (2 * π)⁻¹ • (∫ θ in (0 : ℝ)..2 * π, ∫ y in D, f θ y) =
        ∫ y in D, (2 * π)⁻¹ • (∫ θ in (0 : ℝ)..2 * π, f θ y)
      rw [intervalIntegral_integral_swap (f := f) hi,integral_smul]
    _ = ∫ _y in D, G x := setIntegral_congr_fun measurableSet_closedBall (fun {y} hy => line y hy)
    _ = _ := setIntegral_const _

/-- Product planar volume in the supremum norm, including the empty product. -/
theorem n6MeanPolydisc (x : V) (r : ℝ) (hr : 0 < r) (F : V → ℂ)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ F y) :
    π^g * r^(2*g) * ‖F x‖^2 ≤ ∫ y in closedBall x r, ‖F y‖^2 := by
  have vol : volume.real (closedBall x r) = π^g * r^(2*g) := by
    rw [measureReal_def,MeasureTheory.volume_pi_closedBall x hr.le]
    simp only [Complex.volume_closedBall,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal]
    change (r^2 * π)^g = _
    rw [mul_pow,← pow_mul,mul_comm]
  have mean := n6DiscMean x r (fun y => F y ^ 2) (fun y hy => (hf y hy).pow 2)
  have h := norm_integral_le_integral_norm (μ := volume.restrict (closedBall x r))
    (fun y => F y ^ 2)
  rw [mean,norm_smul,Real.norm_of_nonneg measureReal_nonneg,vol] at h
  simpa only [norm_pow] using h

#print axioms n6MeanPolydisc
end
end Q484.Projection
