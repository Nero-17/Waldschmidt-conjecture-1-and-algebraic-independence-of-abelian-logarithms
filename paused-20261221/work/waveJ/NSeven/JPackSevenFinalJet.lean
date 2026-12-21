import JPackSevenTorusJet
import JPackSevenTorusLift
open Filter Topology
namespace Q484.PackSeven

theorem cube_product_jet_cutoff {d : ℕ} (F G : (Fin d → ℝ) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (q H J m t : ℕ) (C η D : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (hf : ∀ i ω, ContDiff ℝ q (coordSlice F i ω)) (hg : ∀ i ω, ContDiff ℝ q (coordSlice G i ω))
    (hp : ∀ i ω, Function.Periodic (coordSlice F i ω * coordSlice G i ω) 1)
    (hfj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (coordSlice F i ω) x‖ ≤ (2 : ℝ)^H * (C*q/η)^k)
    (hgj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (coordSlice G i ω) x‖ ≤ (C*q/η)^k)
    (hD : 2 * Real.pi ≤ D) (hDm : D ≤ (m : ℝ)^t)
    (hsize : 8 * C * (q : ℝ) ≤ η * (m : ℝ)^2)
    (hL : 1 ≤ ⌈8*C*q/η⌉₊)
    (hbudget : (2*(Nat.log 2 m+1)+3)*d+
      ((Nat.log 2 m+1)*t+1+2*(Nat.log 2 m+1))*J+H+1 ≤ q)
    (hslope : J+d+1 ≤ q) :
    ∀ k ≤ J, ∀ i : Fin k → Fin d, ∀ x : Fin d → ℝ,
      ‖coordJet (fun x => F x * G x) k i x -
        ∑ u ∈ integerBox d ⌈8*C*q/η⌉₊,
          jetCoeff (cubeCoefficient F G) i u * inversePhase u x‖ ≤ (1/2 : ℝ)^q := by
  obtain ⟨f, hlift⟩ := cube_torus_lift F G hF hG hp
  exact torus_jet_application F G hF hG f hlift q H J m t C η D hC hη hf hg hp hfj hgj
    hD hDm hsize hL hbudget hslope

end Q484.PackSeven
