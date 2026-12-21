import JPackSevenJetLimit
open Filter Topology
namespace Q484.PackSeven

theorem cube_jet_cutoff {d : ℕ} (F G : (Fin d → ℝ) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (q H J m t : ℕ) (C η D : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (hf : ∀ i ω, ContDiff ℝ q (coordSlice F i ω)) (hg : ∀ i ω, ContDiff ℝ q (coordSlice G i ω))
    (hp : ∀ i ω, Function.Periodic (coordSlice F i ω * coordSlice G i ω) 1)
    (hfj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (coordSlice F i ω) x‖ ≤ (2 : ℝ)^H * (C*q/η)^k)
    (hgj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (coordSlice G i ω) x‖ ≤ (C*q/η)^k)
    (hD : 1 ≤ D) (hDm : D ≤ (m : ℝ)^t)
    (hsize : 8 * C * (q : ℝ) ≤ η * (m : ℝ)^2)
    (hL : 1 ≤ ⌈8*C*q/η⌉₊)
    (hbudget : (2*(Nat.log 2 m+1)+3)*d+
      ((Nat.log 2 m+1)*t+1+2*(Nat.log 2 m+1))*J+H+1 ≤ q)
    (hslope : J+d+1 ≤ q) :
    ∀ k ≤ J, ∀ i : Fin k → Fin d, ∀ lam : Fin k → (Fin d → ℤ) → ℂ,
      (∀ u a, ‖lam a u‖ ≤ D * |(u (i a) : ℝ)|) →
      ∃ S : ℂ, Tendsto (fun n : ℕ => ∑ u ∈ integerBox d (2^n * ⌈8*C*q/η⌉₊),
        (∏ a, lam a u) * cubeCoefficient F G u) atTop (𝓝 S) ∧
        ‖S - ∑ u ∈ integerBox d ⌈8*C*q/η⌉₊,
          (∏ a, lam a u) * cubeCoefficient F G u‖ ≤ (1/2 : ℝ)^q := by
  intro k hk i lam hlam
  obtain ⟨hs,hb⟩ := cube_cutoff_tail F G hF hG (fun u => ∏ a, lam a u) q H J m t
    C η D hC hη hf hg hp hfj hgj (zero_le_one.trans hD) hDm hsize
    (fun _ u hu => jet_weight D hD hL hk u hu i lam (hlam u)) hbudget hslope
  exact box_cutoff_limit (L := ⌈8*C*q/η⌉₊)
    (fun u => (∏ a, lam a u) * cubeCoefficient F G u) hs q hb

end Q484.PackSeven
