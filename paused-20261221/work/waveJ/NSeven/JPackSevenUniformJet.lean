import JPackSevenJetAbsolute
import JPackSevenInversePhase
open Filter Topology
namespace Q484.PackSeven

theorem cube_uniform_jet {d : ℕ} (F G : (Fin d → ℝ) → ℂ) (hF : Continuous F) (hG : Continuous G)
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
    ∀ k ≤ J, ∀ i : Fin k → Fin d,
      Summable (fun u => ‖jetCoeff (cubeCoefficient F G) i u‖) ∧
      ∀ x : Fin d → ℝ,
        ‖(∑' u, jetCoeff (cubeCoefficient F G) i u * inversePhase u x) -
          ∑ u ∈ integerBox d ⌈8*C*q/η⌉₊,
            jetCoeff (cubeCoefficient F G) i u * inversePhase u x‖ ≤ (1/2 : ℝ)^q := by
  intro k hk i
  have h1 : 1 ≤ D := by linarith [Real.pi_gt_three]
  have hfq (u : Fin d → ℤ) (a : Fin k) :
      ‖frequency (u (i a))‖ ≤ D * |(u (i a) : ℝ)| := by
    rw [frequency_norm]
    exact mul_le_mul_of_nonneg_right hD (abs_nonneg _)
  have hs : Summable (fun u => ‖jetCoeff (cubeCoefficient F G) i u‖) :=
    (cube_jet_absolute F G hF hG q H J m t C η D hC hη hf hg hp hfj hgj
      h1 hDm hsize hL hbudget hslope k hk i (fun a u => frequency (u (i a))) hfq).1
  refine ⟨hs, ?_⟩
  intro x
  let w := fun u : Fin d → ℤ => (∏ a, frequency (u (i a))) * inversePhase u x
  have hw : ∀ n, ∀ u ∈ integerShell d ⌈8*C*q/η⌉₊ n,
      ‖w u‖ ≤ (D * ((2 : ℝ)^(n+1) * (⌈8*C*q/η⌉₊ : ℝ)))^J := by
    intro n u hu
    unfold w
    rw [norm_mul, inversePhase_unit, mul_one]
    exact jet_weight D h1 hL hk u hu i (fun a v => frequency (v (i a))) (hfq u)
  obtain ⟨ha,hb⟩ := cube_cutoff_tail F G hF hG w q H J m t C η D hC hη hf hg hp
    hfj hgj (zero_le_one.trans h1) hDm hsize hw hbudget hslope
  have he (u : Fin d → ℤ) :
      w u * cubeCoefficient F G u = jetCoeff (cubeCoefficient F G) i u * inversePhase u x := by
    unfold w jetCoeff
    ring
  simp_rw [he] at ha hb
  have hx : Summable (fun u => ‖jetCoeff (cubeCoefficient F G) i u * inversePhase u x‖) := by
    simpa only [norm_mul, inversePhase_unit, mul_one] using hs
  exact box_cutoff_of_hasSum hL _ _ hx.of_norm.hasSum ha q hb

end Q484.PackSeven
