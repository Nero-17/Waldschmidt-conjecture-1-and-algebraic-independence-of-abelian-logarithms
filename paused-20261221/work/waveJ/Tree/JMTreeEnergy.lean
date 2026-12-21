import JLTreeMean
namespace Q484.IntegralFirst
open Finset

theorem joint_sweep_energy_mean {ι κ α : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] (nodes : Finset α)
    (V : α → κ → ι → ℝ) (x : α → ι → ℝ) :
    (∑ ω : Equiv.Perm ι × (ι → Bool),
      ∑ a ∈ nodes, Real.sqrt (∑ r, (∑ i,
        signedEntry (V a) ω.1 ω.2 r i * x a i) ^ 2)) /
      (Fintype.card (Equiv.Perm ι × (ι → Bool)) : ℝ) ≤
      ∑ a ∈ nodes, Real.sqrt (((∑ r, ∑ k, V a r k ^ 2) * ∑ i, x a i ^ 2) /
        (Fintype.card ι : ℝ)) := by
  refine joint_sweep_mean nodes V x (fun a => Real.sqrt
    (((∑ r, ∑ k, V a r k ^ 2) * ∑ i, x a i ^ 2) / (Fintype.card ι : ℝ)))
    (fun _ _ => Real.sqrt_nonneg _) ?_
  intro a _
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]

end Q484.IntegralFirst
