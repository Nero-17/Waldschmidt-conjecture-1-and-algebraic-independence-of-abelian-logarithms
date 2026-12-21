import JPackSevenJetApplication
import JPackSevenTorusCoeff
open Filter Topology
namespace Q484.PackSeven

theorem torus_jet_application {d : ℕ} (F G : (Fin d → ℝ) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (f : C(UnitAddTorus (Fin d), ℂ)) (hlift : ∀ x, f (torusPoint x) = F x * G x)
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
  have h := cube_uniform_jet F G hF hG q H J m t C η D hC hη hf hg hp hfj hgj
    hD hDm hsize hL hbudget hslope
  have hs : Summable (fun u => ‖cubeCoefficient F G u‖) := by
    simpa only [jetCoeff, Fin.prod_univ_zero, one_mul] using
      (h 0 (Nat.zero_le J) (Fin.elim0 : Fin 0 → Fin d)).1
  have he : inverseSeries (cubeCoefficient F G) = fun x => F x * G x :=
    (torus_series_pullback f (cubeCoefficient F G) torusPoint
      (torus_coeff f F G hlift) torus_phase hs).trans (funext hlift)
  rw [← he]
  exact cube_jet_application F G hF hG q H J m t C η D hC hη hf hg hp hfj hgj
    hD hDm hsize hL hbudget hslope

end Q484.PackSeven
