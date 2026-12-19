import Q484.MixedFull.ProductRetainedJets
import Q484.MixedFull.MarkedTorusBound

namespace Q484.Mixed
open Q484.FourierCut MvPolynomial
variable {d L H q J B : ℕ} {K η ρ δ M : ℝ} {Ω : Set (Fin d → ℝ)}

theorem markedRetainedJets (f : (Fin d → ℂ) → ℂ)
    (s L₀ : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ) (cut : ℕ)
    (hf : ∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticOnNhd ℂ f (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖f y‖ ≤ M)
    (hm : M * Real.exp ((‖L₀‖ + ‖s‖ * ‖b‖) * (1 + ρ)) ≤ (2 : ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < L) (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) :
    retainedJets Ω η L H q J v (f * markedTorusSymbol s L₀ b cut) :=
  productRetainedJets f _ hf (fun x hx => markedTorusSymbol_ball s L₀ b cut x hx)
    hm hη hρ hδ hu hl ha hcut cost hB hd v hK hdir

theorem markedPolynomialRetainedJets {F σ : Type*} [Field F] {D : ℕ} {W : ℝ}
    (τ : F →+* ℂ) (p : MvPolynomial σ F) (z : (Fin d → ℂ) → σ → ℂ)
    (s L₀ : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ) (cut : ℕ)
    (hD : p.totalDegree ≤ D) (hW : 1 ≤ W) (hz : generatorBalls z Ω η ρ W)
    (hm : (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * W ^ D *
      Real.exp ((‖L₀‖ + ‖s‖ * ‖b‖) * (1 + ρ)) ≤ (2 : ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < L) (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) :
    retainedJets Ω η L H q J v
      (conjugatePolynomial τ p z * markedTorusSymbol s L₀ b cut) :=
  markedRetainedJets _ s L₀ b cut (fun x hx => polyBall τ p z hD hW (hz x hx).1 (hz x hx).2)
    hm hη hρ hδ hu hl ha hcut cost hB hd v hK hdir

end Q484.Mixed
