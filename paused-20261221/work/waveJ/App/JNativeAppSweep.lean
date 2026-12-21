import JZAppSweep

namespace Q484.JAppHetero

variable {ι β γ Ω : Type} {α : ι → Type}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [Fintype β] [Fintype γ] [Fintype Ω] [Nonempty Ω]

private theorem scaled_sq (D c t : ℝ) (hd : 0 < D) :
    (c * Real.sqrt D * t)^2 / D = (c * t)^2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]
  field_simp
  <;> ring
set_option maxHeartbeats 1000000 in
/-- Appendix B, lines 5173–5190. Each channel has its own incoming
tensor and node matrix, but both use the same earlier choices and signs. -/
theorem strict_two_channel_sweep_max
    (V : Bool → ℕ → β → ((i : ι) → α i) → ℝ)
    (U : Bool → ℕ → Ω → γ → ((i : ι) → α i) → ℝ)
    (n : ℕ) (l ε A : ℝ) (he : 0 < ε)
    (hb : ∀ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      (∑ b : Bool,
        ((∑ z, ∑ a, V b j a z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ)) *
        ((∑ ω, ∑ k, ∑ x, U b j ω k x ^ 2) / (Fintype.card Ω : ℝ))) ≤
        ((2 : ℝ) ^ (A / 2) * (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ))) ^ 2) :
    ∃ (ω : Ω) (p : (i : ι) → Equiv.Perm (α i)) (σ : (i : ι) → α i → Bool),
      ∀ (b : Bool) (a : β) (k : γ),
      |(∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ∑ x, (wordSign σ x * V b j a (permWords p x)) * U b j ω k x)| ≤ 
        ((2 : ℝ) ^ (A / 2) * ((2 : ℝ) ^ (-l) * (1 + 3 * ε)) ^ n) := by
  let D : ℝ := ((Fintype.card (Ω × ((i : ι) → Equiv.Perm (α i))) : ℝ) * Fintype.card ((i : ι) → α i → Bool))
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨ω,p,σ,h⟩ := strict_two_channel_sweep V U n l ε
    ((2 : ℝ) ^ (A / 2) * Real.sqrt D) he (by positivity)
    (by
      intro j hj
      rw [scaled_sq D _ _ hd]
      exact hb j hj)
  refine ⟨ω,p,σ,?_⟩
  intro b a k
  have H := h b a k
  rw [scaled_sq D _ _ hd] at H
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt H).trans (Real.sqrt_sq (by positivity)).le

end Q484.JAppHetero
