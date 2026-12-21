import JPackSevenCube
import JPackSevenPolynomialCut
open MeasureTheory
namespace Q484.PackSeven
noncomputable section

def other_phase {d : ℕ} (u : Fin d → ℤ) (i : Fin d) (ω : Fin d → ℝ) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, phase (u j) (ω j)

theorem other_phase_unit {d : ℕ} (u : Fin d → ℤ) (i : Fin d) (ω : Fin d → ℝ) :
    ‖other_phase u i ω‖ = 1 := by
  unfold other_phase
  rw [norm_prod]
  simp only [phase_unit, Finset.prod_const_one]

theorem other_phase_continuous {d : ℕ} (u : Fin d → ℤ) (i : Fin d) :
    Continuous (other_phase u i) := by
  exact finite_phase_continuous u (Finset.univ.erase i)

theorem phase_updated {d : ℕ} (u : Fin d → ℤ) (i : Fin d) (ω : Fin d → ℝ) (t : ℝ) :
    (∏ j, phase (u j) (Function.update ω i t j)) = phase (u i) t * other_phase u i ω := by
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => phase (u j) (Function.update ω i t j)) (Finset.mem_univ i), Function.update_self]
  unfold other_phase
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
theorem phase_cutoff_tail {d : ℕ} {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f g : Fin d → Ω → ℝ → ℂ) (coord : Ω → Fin d → ℝ)
    (c w : (Fin d → ℤ) → ℂ) (q H J m t : ℕ) (C η D : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (hcoord : Continuous coord)
    (hf : ∀ i ω, ContDiff ℝ q (f i ω)) (hg : ∀ i ω, ContDiff ℝ q (g i ω))
    (hp : ∀ i ω, Function.Periodic (f i ω * g i ω) 1)
    (hjoint : ∀ i, Continuous (fun p : Ω × ℝ => f i p.1 p.2 * g i p.1 p.2))
    (hfj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (f i ω) x‖ ≤ (2 : ℝ)^H * (C*q/η)^k)
    (hgj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q, ‖iteratedDeriv k (g i ω) x‖ ≤ (C*q/η)^k)
    (hslice : ∀ u i, c u = ∫ p : Ω × ℝ,
        (f i p.1 p.2 * g i p.1 p.2) * ∏ j, phase (u j) (Function.update (coord p.1) i p.2 j)
          ∂(ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hD : 0 ≤ D) (hDm : D ≤ (m : ℝ)^t)
    (hsize : 8 * C * (q : ℝ) ≤ η * (m : ℝ)^2)
    (hw : ∀ n, ∀ u ∈ integerShell d ⌈8*C*q/η⌉₊ n,
      ‖w u‖ ≤ (D * ((2 : ℝ)^(n+1) * (⌈8*C*q/η⌉₊ : ℝ)))^J)
    (hbudget : (2*(Nat.log 2 m+1)+3)*d+
      ((Nat.log 2 m+1)*t+1+2*(Nat.log 2 m+1))*J+H+1 ≤ q)
    (hslope : J+d+1 ≤ q) :
    Summable (fun n => ‖∑ u ∈ integerShell d ⌈8*C*q/η⌉₊ n, w u * c u‖) ∧
      ‖∑' n, ∑ u ∈ integerShell d ⌈8*C*q/η⌉₊ n, w u * c u‖ ≤ (1/2 : ℝ)^q := by
  refine polynomial_cutoff_tail ν f g (fun u i ω => other_phase u i (coord ω))
    c w q H J m t C η D hC hη (fun u i ω => other_phase_unit u i _)
    (fun u i => (other_phase_continuous u i).comp hcoord)
    hf hg hp hjoint hfj hgj ?_ hD hDm hsize hw hbudget hslope
  intro u i
  rw [hslice u i]
  apply integral_congr_ae
  filter_upwards with p
  rw [phase_updated, mul_assoc (f i p.1 p.2 * g i p.1 p.2)]

end
end Q484.PackSeven

