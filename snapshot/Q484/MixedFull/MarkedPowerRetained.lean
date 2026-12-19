import Q484.MixedFull.ProductRetainedJets
import Q484.MixedFull.MarkedTorusPower
import Q484.FourierCut.JetScale

namespace Q484.Mixed
open Q484.FourierCut MvPolynomial
variable {d L H q J B : ℕ} {K η ρ δ M : ℝ} {Ω : Set (Fin d → ℝ)}

theorem markedPowerRetainedJets (f : (Fin d → ℂ) → ℂ)
    (s L₀ : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ) (cut : ℕ)
    (hf : ∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticOnNhd ℂ f (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖f y‖ ≤ M)
    (hm : M * (Real.exp (‖L₀‖ * (1 + ρ)) * (1 + ‖s‖ * ‖b‖ * (1 + ρ)) ^ cut) ≤ (2 : ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < L) (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) :
    retainedJets Ω η L H q J v (f * markedTorusSymbol s L₀ b cut) :=
  productRetainedJets f _ hf (fun x hx => markedTorusSymbol_power_ball s L₀ b cut x hx)
    hm hη hρ hδ hu hl ha hcut cost hB hd v hK hdir

theorem markedPowerPolynomialRetainedJets {F σ : Type*} [Field F] {D : ℕ} {W : ℝ}
    (τ : F →+* ℂ) (p : MvPolynomial σ F) (z : (Fin d → ℂ) → σ → ℂ)
    (s L₀ : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ) (cut : ℕ)
    (hD : p.totalDegree ≤ D) (hW : 1 ≤ W) (hz : generatorBalls z Ω η ρ W)
    (hm : (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * W ^ D *
      (Real.exp (‖L₀‖ * (1 + ρ)) * (1 + ‖s‖ * ‖b‖ * (1 + ρ)) ^ cut) ≤ (2 : ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < L) (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) :
    retainedJets Ω η L H q J v
      (conjugatePolynomial τ p z * markedTorusSymbol s L₀ b cut) :=
  markedPowerRetainedJets _ s L₀ b cut (fun x hx => polyBall τ p z hD hW (hz x hx).1 (hz x hx).2)
    hm hη hρ hδ hu hl ha hcut cost hB hd v hK hdir

end Q484.Mixed

namespace Q484.Mixed
open Q484.FourierCut
open Filter Q484.Scales

theorem markedPowerJetPolynomialTruncation {F σ : Type*} [Field F]
    {m D : ℕ → ℕ} (h : PaperScale m D)
    {a s T c : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hT : 0 ≤ T) (hc : 0 ≤ c)
    {l : ℕ} (hk : 2 ≤ l) (d e k : ℕ) :
    ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let P := precision a (m i) (D i)
      let q := ⌈P * x ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * x ^ (s + T + (k : ℝ) + 70 + c + 1)⌉₊
      ∀ (H J n : ℕ) (K η ρ δ W : ℝ) (Ω : Set (Fin d → ℝ))
        (τ : F →+* ℂ) (p : MvPolynomial σ F) (z : (Fin d → ℂ) → σ → ℂ)
        (s₀ L₀ : (Fin d → ℂ) →L[ℂ] ℂ) (b : ℂ) (cut : ℕ)
        (v : Fin d → Fin d → ℂ),
        (H : ℝ) ≤ P * x ^ s → J ≤ m i * ⌈x⌉₊ ^ (k+65) →
        1 ≤ K → K ≤ (m i : ℝ) ^ e → (x ^ c)⁻¹ ≤ η → (x ^ c)⁻¹ ≤ ρ →
        p.totalDegree ≤ n → 1 ≤ W → generatorBalls z Ω η ρ W →
        (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * W ^ n *
          (Real.exp (‖L₀‖ * (1 + ρ)) * (1 + ‖s₀‖ * ‖b‖ * (1 + ρ)) ^ cut) ≤ (2 : ℝ) ^ H →
        0 < δ → (∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ) →
        2 * Real.pi ≤ K → (∀ j, (∑ r, ‖v j r‖) * (2 * Real.pi) ≤ K) →
        0 < L ∧ 0 < ⌊x⌋₊ ∧ L * ⌊x⌋₊ ^ 40 ≤ m i ^ l ∧ L ≤ m i ^ 2 ∧
        retainedJets Ω η L H q J v (conjugatePolynomial τ p z * markedTorusSymbol s₀ L₀ b cut) := by
  filter_upwards [jet_chart_scale h ha hs hT hc hk d e k] with i hi
  intro x P q L H J n K η ρ δ W Ω τ p z s₀ L₀ b cut v hh hj hK hu hη hρ hn hw hz hm hδ hΩ hπ hv
  obtain ⟨hl, hr, hgrid, hsq, hcut, cost, hb, hd⟩ :=
    hi H J K η ρ hh hj hK hu hη hρ
  have hx : 0 < x := smoothR_pos _
  have hp : 0 < (x ^ c)⁻¹ := by positivity
  exact ⟨hl, hr, hgrid, hsq, markedPowerPolynomialRetainedJets τ p z s₀ L₀ b cut hn hw hz hm
    (hp.trans_le hη) (hp.trans_le hρ) hδ hΩ hl hK hcut cost hb hd v hπ hv⟩

end Q484.Mixed
