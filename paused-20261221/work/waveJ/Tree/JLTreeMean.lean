import JKTreeJoint

namespace Q484.IntegralFirst
open Finset

private theorem sample_mean_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∑ ω, f ω ^ 2 ≤ (Fintype.card Ω : ℝ) * B ^ 2) :
    (∑ ω, f ω) / (Fintype.card Ω : ℝ) ≤ B := by
  have hc : (0 : ℝ) < Fintype.card Ω := by positivity
  apply (div_le_iff₀ hc).mpr
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Ω => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  have hs : (∑ ω, f ω) ^ 2 ≤ (B * (Fintype.card Ω : ℝ)) ^ 2 := by
    exact (cs.trans (mul_le_mul_of_nonneg_left h hc.le)).trans_eq (by ring)
  exact le_of_sq_le_sq hs (mul_nonneg hB hc.le)

theorem joint_sweep_mean {ι κ α : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] (nodes : Finset α)
    (V : α → κ → ι → ℝ) (x : α → ι → ℝ) (b : α → ℝ)
    (hb : ∀ a ∈ nodes, 0 ≤ b a)
    (budget : ∀ a ∈ nodes, (∑ r, ∑ k, V a r k ^ 2) * (∑ i, x a i ^ 2) ≤
      (Fintype.card ι : ℝ) * b a ^ 2) :
    (∑ ω : Equiv.Perm ι × (ι → Bool),
      ∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
        signedEntry (V a) ω.1 ω.2 r i * x a i) ^ 2)) /
      (Fintype.card (Equiv.Perm ι × (ι → Bool)) : ℝ) ≤ ∑ a ∈ nodes, b a := by
  exact sample_mean_le (fun ω : Equiv.Perm ι × (ι → Bool) =>
    ∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
      signedEntry (V a) ω.1 ω.2 r i * x a i) ^ 2)) _ (sum_nonneg hb)
    (joint_sweep_rms nodes V x b hb budget)

end Q484.IntegralFirst
