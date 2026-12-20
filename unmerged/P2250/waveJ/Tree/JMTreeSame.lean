import JLTreeChoice

namespace Q484.IntegralFirst
open Finset Filter

theorem eventual_joint_sweep_components {ε l A δ : ℝ} (he : 0 ≤ ε)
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
      ∃ (σ : Equiv.Perm ι) (sign : ι → Bool), ∀ a ∈ nodes,
        Real.sqrt (∑ r, (∑ i, signedEntry (V a) σ sign r i * x a i) ^ 2) < δ ∧
        ∀ r, |∑ i, signedEntry (V a) σ sign r i * x a i| < δ := by
  filter_upwards [eventual_joint_sweep_choice (A := A) he hl hd] with n hn
  intro ι κ α fi di ni fk nodes V x b hb budget total
  obtain ⟨σ, sign, h⟩ := hn nodes V x b hb budget total
  refine ⟨σ, sign, ?_⟩
  intro a ha
  have node : Real.sqrt (∑ r, (∑ i, signedEntry (V a) σ sign r i * x a i) ^ 2) < δ :=
    lt_of_le_of_lt (single_le_sum (f := fun c =>
      Real.sqrt (∑ r, (∑ i, signedEntry (V c) σ sign r i * x c i) ^ 2))
      (fun _ _ => Real.sqrt_nonneg _) ha) h
  refine ⟨node, ?_⟩
  intro r
  rw [← Real.sqrt_sq_eq_abs]
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt (single_le_sum
    (f := fun k => (∑ i, signedEntry (V a) σ sign k i * x a i) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ r))) node

end Q484.IntegralFirst
