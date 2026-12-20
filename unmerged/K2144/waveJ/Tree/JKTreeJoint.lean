import JKTreeGram
import JKTreeRMS

namespace Q484.IntegralFirst
open Finset

theorem joint_sweep_rms {ι κ α : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] (nodes : Finset α)
    (V : α → κ → ι → ℝ) (x : α → ι → ℝ) (b : α → ℝ)
    (hb : ∀ a ∈ nodes, 0 ≤ b a)
    (budget : ∀ a ∈ nodes, (∑ r, ∑ k, V a r k ^ 2) * (∑ i, x a i ^ 2) ≤
      (Fintype.card ι : ℝ) * b a ^ 2) :
    (∑ ω : Equiv.Perm ι × (ι → Bool),
      (∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
        signedEntry (V a) ω.1 ω.2 r i * x a i) ^ 2)) ^ 2) ≤
      (Fintype.card (Equiv.Perm ι × (ι → Bool)) : ℝ) * (∑ a ∈ nodes, b a) ^ 2 := by
  refine common_sample_rms nodes (fun a (ω : Equiv.Perm ι × (ι → Bool)) =>
    Real.sqrt (∑ r, (∑ i, signedEntry (V a) ω.1 ω.2 r i * x a i) ^ 2)) b hb ?_
  intro a ha
  have cancel (r : Equiv.Perm ι × (ι → Bool)) :
      (Real.sqrt (∑ k, (∑ i, signedEntry (V a) r.1 r.2 k i * x a i) ^ 2)) ^ 2 =
        ∑ k, (∑ i, signedEntry (V a) r.1 r.2 k i * x a i) ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  simp only [cancel]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card ι by positivity)
  rw [signed_sweep_energy]
  calc
    _ = (Fintype.card (ι → Bool) : ℝ) * Fintype.card (Equiv.Perm ι) *
      ((∑ r, ∑ k, V a r k ^ 2) * ∑ i, x a i ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (budget a ha) (by positivity :
      (0 : ℝ) ≤ Fintype.card (ι → Bool) * (Fintype.card (Equiv.Perm ι) : ℝ))).trans_eq
      (by ring)

end Q484.IntegralFirst
