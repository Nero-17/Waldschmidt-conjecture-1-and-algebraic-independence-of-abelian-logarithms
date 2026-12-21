import JPackSevenCube
import JPackSevenPhaseCut
open MeasureTheory
namespace Q484.PackSeven
noncomputable section

def cubeCoefficient {d : ℕ} (F G : (Fin d → ℝ) → ℂ) (u : Fin d → ℤ) : ℂ :=
  ∫ x, F x * G x * (∏ j, phase (u j) (x j))
    ∂(Measure.pi (fun _ : Fin d => volume.restrict (Set.Ioc (0 : ℝ) 1)))

def coordSlice {d : ℕ} (F : (Fin d → ℝ) → ℂ) (i : Fin d) (ω : Fin d → ℝ) (t : ℝ) : ℂ :=
  F (Function.update ω i t)

theorem cube_cutoff_tail {d : ℕ} (F G : (Fin d → ℝ) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (w : (Fin d → ℤ) → ℂ) (q H J m t : ℕ) (C η D : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (hf : ∀ i ω, ContDiff ℝ q (coordSlice F i ω)) (hg : ∀ i ω, ContDiff ℝ q (coordSlice G i ω))
    (hp : ∀ i ω, Function.Periodic (coordSlice F i ω * coordSlice G i ω) 1)
    (hfj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (coordSlice F i ω) x‖ ≤ (2 : ℝ)^H * (C*q/η)^k)
    (hgj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (coordSlice G i ω) x‖ ≤ (C*q/η)^k)
    (hD : 0 ≤ D) (hDm : D ≤ (m : ℝ)^t)
    (hsize : 8 * C * (q : ℝ) ≤ η * (m : ℝ)^2)
    (hw : ∀ n, ∀ u ∈ integerShell d ⌈8*C*q/η⌉₊ n,
      ‖w u‖ ≤ (D * ((2 : ℝ)^(n+1) * (⌈8*C*q/η⌉₊ : ℝ)))^J)
    (hbudget : (2*(Nat.log 2 m+1)+3)*d+
      ((Nat.log 2 m+1)*t+1+2*(Nat.log 2 m+1))*J+H+1 ≤ q)
    (hslope : J+d+1 ≤ q) :
    Summable (fun n => ‖∑ u ∈ integerShell d ⌈8*C*q/η⌉₊ n, w u * cubeCoefficient F G u‖) ∧
      ‖∑' n, ∑ u ∈ integerShell d ⌈8*C*q/η⌉₊ n, w u * cubeCoefficient F G u‖ ≤ (1/2 : ℝ)^q := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  refine phase_cutoff_tail (Measure.pi (fun _ : Fin d => μ)) (coordSlice F) (coordSlice G)
    id (cubeCoefficient F G) w q H J m t C η D hC hη continuous_id hf hg hp ?_
    hfj hgj ?_ hD hDm hsize hw hbudget hslope
  · intro i
    exact (hF.comp (update_continuous i)).mul (hG.comp (update_continuous i))
  · intro u i
    exact cube_slice i u F G hF hG μ

end
end Q484.PackSeven
