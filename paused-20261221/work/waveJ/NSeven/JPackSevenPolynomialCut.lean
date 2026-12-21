import JPackSevenSmoothCutoff
import JPackSevenParameters
import JPackSevenActualShell
open MeasureTheory
namespace Q484.PackSeven

theorem polynomial_cutoff_tail {d : ℕ} {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f g : Fin d → Ω → ℝ → ℂ) (χ : (Fin d → ℤ) → Fin d → Ω → ℂ)
    (c w : (Fin d → ℤ) → ℂ) (q H J m t : ℕ) (C η D : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (hχ : ∀ u i ω, ‖χ u i ω‖ = 1) (hχc : ∀ u i, Continuous (χ u i))
    (hf : ∀ i ω, ContDiff ℝ q (f i ω)) (hg : ∀ i ω, ContDiff ℝ q (g i ω))
    (hp : ∀ i ω, Function.Periodic (f i ω * g i ω) 1)
    (hjoint : ∀ i, Continuous (fun p : Ω × ℝ => f i p.1 p.2 * g i p.1 p.2))
    (hfj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (f i ω) x‖ ≤ (2 : ℝ)^H * (C*q/η)^k)
    (hgj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q, ‖iteratedDeriv k (g i ω) x‖ ≤ (C*q/η)^k)
    (hslice : ∀ u i, c u = ∫ p : Ω × ℝ,
        (f i p.1 p.2 * g i p.1 p.2 * phase (u i) p.2) * χ u i p.1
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
  have hm : m ≤ 2^(Nat.log 2 m+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have hD' : D ≤ (2 : ℝ)^((Nat.log 2 m+1)*t) := by
    rw [pow_mul]
    exact hDm.trans (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm) t)
  have hL : ⌈8*C*q/η⌉₊ ≤ m^2 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    apply (div_le_iff₀ hη).mpr
    rwa [mul_comm ((m : ℝ)^2) η]
  have he : 4*(C*(q : ℝ)/η+C*q/η) = 8*C*q/η := by ring
  have h := smooth_cutoff_tail ν f g χ c w q H
    (((Nat.log 2 m+1)*t+1+2*(Nat.log 2 m+1))*J) J ((2*(Nat.log 2 m+1)+3)*d)
    (C*q/η) (by positivity) hχ hχc hf hg hp hjoint hfj hgj hslice
  rw [he] at h
  exact h (cutoff_box_bits _ m _ d hL hm)
    (fun n u hu => (hw n u hu).trans (cutoff_weight_bits _ m _ _ J n D hL hm hD hD'))
    hbudget hslope

end Q484.PackSeven
