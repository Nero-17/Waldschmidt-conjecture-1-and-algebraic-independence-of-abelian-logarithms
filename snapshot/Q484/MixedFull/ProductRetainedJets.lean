import Q484.FourierCut.Polynomial

namespace Q484.Mixed
open Q484.FourierCut MvPolynomial
variable {d L H q J B : ℕ} {K η ρ δ M : ℝ} {Ω : Set (Fin d → ℝ)}

theorem productRetainedJets {A : ℝ} (f g : (Fin d → ℂ) → ℂ)
    (hf : ∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticOnNhd ℂ f (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖f y‖ ≤ M)
    (hg : ∀ x : Fin d → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      AnalyticOnNhd ℂ g (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖g y‖ ≤ A)
    (hm : M * A ≤ (2 : ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < L) (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) :
    retainedJets Ω η L H q J v (f * g) := by
  refine chart_retained_error (F := fun x => (f*g) (fun j => (x j : ℂ)))
    hη hρ hδ hu (fun _ => f*g) ?_ hl ha hcut cost hB hd v hK hdir
  intro x hx
  have hmem : x ∈ Ω := by
    by_contra h
    exact hη.not_ge (hx.le.trans (Metric.infDist_zero_of_mem (show x ∈ Ωᶜ from h)).le)
  obtain ⟨hf₁,hf₂⟩ := hf x hx
  obtain ⟨hg₁,hg₂⟩ := hg x (fun i => ⟨hδ.le.trans (hu x hmem i).1,
    (hu x hmem i).2.trans (sub_le_self _ hδ.le)⟩)
  refine ⟨fun y hy => (hf₁ y hy).mul (hg₁ y hy), ?_, Filter.EventuallyEq.rfl⟩
  intro y hy
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_mul (hf₂ y hy) (hg₂ y hy) (norm_nonneg _)
    ((norm_nonneg _).trans (hf₂ y hy))).trans hm

end Q484.Mixed
