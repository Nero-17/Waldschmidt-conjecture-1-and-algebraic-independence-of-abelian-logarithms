import JPTreeEnergy
import JLTreeChoice
namespace Q484.IntegralFirst
open Finset Filter

theorem joint_sweep_coordinate_mean {ι κ α : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    (nodes : Finset α) (V : α → κ → ι → ℝ) (x : α → ι → ℝ)
    (v : α → κ → ℝ) (u : α → ℝ)
    (hv : ∀ a ∈ nodes, ∀ r i, |V a r i| ≤ v a r)
    (hu : ∀ a ∈ nodes, ∀ i, |x a i| ≤ u a) :
    (∑ ω : Equiv.Perm ι × (ι → Bool),
      ∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
        signedEntry (V a) ω.1 ω.2 r i * x a i) ^ 2)) /
      (Fintype.card (Equiv.Perm ι × (ι → Bool)) : ℝ) ≤
      ∑ a ∈ nodes, Real.sqrt ((∑ r, v a r ^ 2) *
        ((Fintype.card ι : ℝ) * u a ^ 2)) := by
  refine joint_sweep_mean nodes V x
    (fun a => Real.sqrt ((∑ r, v a r ^ 2) *
      ((Fintype.card ι : ℝ) * u a ^ 2)))
    (fun _ _ => Real.sqrt_nonneg _) ?_
  intro a ha
  have h := coordinate_energy (V a) (x a) (v a) (u a) (hv a ha) (hu a ha)
  rw [Real.sq_sqrt (by positivity)]
  exact ((div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card ι)).mp h).trans_eq
    (mul_comm _ _)

theorem eventual_shared_sweep_choice {ε l A δ : ℝ} (he : 0 ≤ ε)
    (hl : Real.log (1 + 3 * ε) / Real.log 2 < l) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι κ α : Type} [Fintype ι] [DecidableEq ι]
      [Nonempty ι] [Fintype κ] (nodes : Finset α)
      (V : α → κ → ι → ℝ) (x : α → ι → ℝ),
      (∀ a ∈ nodes, (nodes.card : ℝ) ^ 2 *
        ((∑ r, ∑ k, V a r k ^ 2) * (∑ i, x a i ^ 2)) ≤
        (Fintype.card ι : ℝ) * ((2 : ℝ) ^ (A / 2) *
          ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
            ε^j * (1+ε)^(n-j) * (n.choose j : ℝ)) ^ 2) →
      ∃ (σ : Equiv.Perm ι) (sign : ι → Bool),
        (∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
          signedEntry (V a) σ sign r i * x a i) ^ 2)) < δ := by
  filter_upwards [eventual_joint_sweep_choice (A := A) he hl hd] with n hn
  intro ι κ α fi di ni fk nodes V x h
  obtain ⟨b, hb, budget, total⟩ := shared_node_budget nodes
    (fun a => (∑ r, ∑ k, V a r k ^ 2) * (∑ i, x a i ^ 2))
    (Fintype.card ι : ℝ)
    ((2 : ℝ) ^ (A / 2) *
      ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ε^j * (1+ε)^(n-j) * (n.choose j : ℝ))
    (by positivity) h
  exact hn nodes V x b hb budget total
end Q484.IntegralFirst
