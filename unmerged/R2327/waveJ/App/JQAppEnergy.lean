import JPAppEnergy

namespace Q484.JAppHetero

variable {ι β γ Ω : Type*} {α : ι → Type*}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [Fintype β] [Fintype γ] [Fintype Ω]

/-- Average over the earlier sweep choices after the fresh node variables. -/
theorem sweep_fresh_step (V : β → ((i : ι) → α i) → ℝ)
    (U : Ω → γ → ((i : ι) → α i) → ℝ) :
    (∑ ω, (∑ p : (i : ι) → Equiv.Perm (α i), ∑ σ : (i : ι) → α i → Bool,
      ∑ j : β, ∑ k : γ, (∑ x, (wordSign σ x * V j (permWords p x)) * U ω k x) ^ 2) /
      ((Fintype.card ((i : ι) → Equiv.Perm (α i)) : ℝ) * Fintype.card ((i : ι) → α i → Bool))) /
      (Fintype.card Ω : ℝ) =
    ((∑ z, ∑ j, V j z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ)) *
      ((∑ ω, ∑ k, ∑ x, U ω k x ^ 2) / (Fintype.card Ω : ℝ)) := by
  simp only [expected_contraction_energy, ← Finset.mul_sum, mul_div_assoc]

/-- A single pair controls every coordinate as well as the full norm. -/
theorem sweep_product_sample {P S J : Type*} [Fintype P] [Fintype S] [Fintype J]
    [Nonempty P] [Nonempty S] (tail : P → S → J → ℝ) (E c : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (step : ∀ i, E (i+1) ≤ c i * E i) (n : ℕ)
    (h : (∑ p, ∑ s, ∑ j, (tail p s j)^2) /
      ((Fintype.card P : ℝ) * Fintype.card S) = E n) :
    ∃ p s, Real.sqrt (∑ j, (tail p s j)^2) ≤
      Real.sqrt (E 0 * ∏ i ∈ Finset.range n, c i) ∧
      ∀ j, |tail p s j| ≤ Real.sqrt (E 0 * ∏ i ∈ Finset.range n, c i) := by
  obtain ⟨p,s,hs⟩ := energy_good_sample tail E c hc step n h
  refine ⟨p,s,hs,fun j => ?_⟩
  have hj : (tail p s j)^2 ≤ ∑ k, (tail p s k)^2 :=
    Finset.single_le_sum (f := fun k => (tail p s k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  exact (Real.sqrt_sq_eq_abs (tail p s j)) ▸ (Real.sqrt_le_sqrt hj).trans hs

/-- Earlier choices are indexed by Ω. The two displayed identities are
the network's incoming and outgoing energy representations at each node. -/
theorem sweep_from_contractions {P S J : Type*} [Fintype P] [Fintype S] [Fintype J]
    [Nonempty P] [Nonempty S] (tail : P → S → J → ℝ) (E : ℕ → ℝ)
    (V : ℕ → β → ((i : ι) → α i) → ℝ)
    (U : ℕ → Ω → γ → ((i : ι) → α i) → ℝ)
    (hin : ∀ t, E t = (∑ ω, ∑ k, ∑ x, U t ω k x ^ 2) / (Fintype.card Ω : ℝ))
    (hout : ∀ t, E (t+1) =
      (∑ ω, (∑ p : (i : ι) → Equiv.Perm (α i), ∑ σ : (i : ι) → α i → Bool,
      ∑ j : β, ∑ k : γ, (∑ x, (wordSign σ x * V t j (permWords p x)) * U t ω k x) ^ 2) /
      ((Fintype.card ((i : ι) → Equiv.Perm (α i)) : ℝ) * Fintype.card ((i : ι) → α i → Bool))) /
      (Fintype.card Ω : ℝ))
    (n : ℕ) (h : (∑ p, ∑ s, ∑ j, (tail p s j)^2) /
      ((Fintype.card P : ℝ) * Fintype.card S) = E n) :
    ∃ p s, Real.sqrt (∑ j, (tail p s j)^2) ≤
      Real.sqrt (E 0 * ∏ t ∈ Finset.range n,
        ((∑ z, ∑ j, V t j z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ))) ∧
      ∀ j, |tail p s j| ≤ Real.sqrt (E 0 * ∏ t ∈ Finset.range n,
        ((∑ z, ∑ j, V t j z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ))) := by
  refine sweep_product_sample tail E
    (fun t => (∑ z, ∑ j, V t j z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ))
    (fun _ => by positivity) ?_ n h
  intro t
  apply le_of_eq
  rw [hout t, sweep_fresh_step, hin t]

end Q484.JAppHetero
