import JKTreeJoint

namespace Q484.IntegralFirst
open Finset Filter

theorem eventual_joint_sweep_choice {ε l A δ : ℝ} (he : 0 ≤ ε)
    (hl : Real.log (1 + 3 * ε) / Real.log 2 < l) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι κ α : Type} [Fintype ι] [DecidableEq ι]
      [Nonempty ι] [Fintype κ] (nodes : Finset α)
      (V : α → κ → ι → ℝ) (x : α → ι → ℝ) (b : α → ℝ),
      (∀ a ∈ nodes, 0 ≤ b a) →
      (∀ a ∈ nodes, (∑ r, ∑ k, V a r k ^ 2) * (∑ i, x a i ^ 2) ≤
        (Fintype.card ι : ℝ) * b a ^ 2) →
      (∑ a ∈ nodes, b a) ≤ (2 : ℝ) ^ (A / 2) *
        ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
          ε^j * (1+ε)^(n-j) * (n.choose j : ℝ) →
      ∃ (σ : Equiv.Perm ι) (sign : ι → Bool),
        (∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
          signedEntry (V a) σ sign r i * x a i) ^ 2)) < δ := by
  filter_upwards [eventual_signed_choice (A := A) he hl hd] with n hn
  intro ι κ α fi di ni fk nodes V x b hb budget total
  obtain ⟨ω, hω⟩ := hn (fun ω : Equiv.Perm ι × (ι → Bool) =>
    ∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
      signedEntry (V a) ω.1 ω.2 r i * x a i) ^ 2))
    ((joint_sweep_rms nodes V x b hb budget).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg hb) total 2)
        (by positivity)))
  exact ⟨ω.1, ω.2, lt_of_le_of_lt (le_abs_self _) hω⟩

end Q484.IntegralFirst
