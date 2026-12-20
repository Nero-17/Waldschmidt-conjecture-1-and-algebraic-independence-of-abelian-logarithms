import JTreeMoment

namespace Q484.IntegralFirst
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem signed_sweep_energy (V : κ → ι → ℝ) (x : ι → ℝ) :
    (Fintype.card ι : ℝ) * (∑ p : Equiv.Perm ι, ∑ s : ι → Bool, ∑ r : κ,
      (∑ i, signedEntry V p s r i * x i) ^ 2) =
      (Fintype.card (ι → Bool) : ℝ) * (Fintype.card (Equiv.Perm ι) : ℝ) *
        (∑ r, ∑ k, V r k ^ 2) * ∑ i, x i ^ 2 := by
  have commute {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (f : α → β → γ → ℝ) :
      (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
    simp_rw [show ∀ a, (∑ b, ∑ c, f a b c) = ∑ c, ∑ b, f a b c from
      fun a => sum_comm]
    exact sum_comm
  have row (r : κ) :
      (Fintype.card ι : ℝ) * (∑ p : Equiv.Perm ι, ∑ s : ι → Bool,
        (∑ i, signedEntry V p s r i * x i) ^ 2) =
      (Fintype.card (ι → Bool) : ℝ) * (Fintype.card (Equiv.Perm ι) : ℝ) *
        (∑ k, V r k ^ 2) * ∑ i, x i ^ 2 := by
    have expand (p : Equiv.Perm ι) (s : ι → Bool) :
        (∑ i, signedEntry V p s r i * x i) ^ 2 =
        ∑ i, ∑ j, signedEntry V p s r i * signedEntry V p s r j * (x i * x j) := by
      rw [pow_two, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp_rw [expand]
    rw [commute (fun p s i => ∑ j, signedEntry V p s r i * signedEntry V p s r j *
      (x i * x j)), mul_sum]
    conv_rhs => rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [commute (fun p s j => signedEntry V p s r i * signedEntry V p s r j *
      (x i * x j)), mul_sum]
    simp_rw [← sum_mul, ← mul_assoc (Fintype.card ι : ℝ), signed_gram_row]
    simp [ite_mul, pow_two, mul_assoc]
  rw [commute (fun p s r => (∑ i, signedEntry V p s r i * x i) ^ 2), mul_sum]
  simp_rw [row, ← sum_mul, ← mul_sum]

end Q484.IntegralFirst
