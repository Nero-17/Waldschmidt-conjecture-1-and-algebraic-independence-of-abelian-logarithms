import Q484.Unnumbered.RectSep
import Q484.Stopping.IndexCard
namespace Q484.Tensor
open Q484.Stopping Real
local notation "Idx" => Fin 3 × Fin 3
theorem rect_norms {N m : ℕ} [NeZero N] [NeZero m] (hm : m ∣ N)
    (H : ℤ) [Fintype (rectSubgroup hm H)] (τ b : ℂ) (hb : b.im ≠ 0) :
    let h := fun i : Idx => sepZ τ b i.1 i.2
    let B := |log (‖b‖ * min 1 |b.im|)|
    let C := log (N:ℝ) + log (1 + (Fintype.card Idx : ℝ) * ‖h‖)
    let S := rectSubgroup hm H
    let A := sampleJets (latticePair S) (latticeNode h) m
    ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
      T * A = 1 ∧ A * T = 1 ∧ (∀ p f, ‖A p f‖ ≤ Real.exp (m * C)) ∧
      ∀ f p, ‖T f p‖ ≤ Real.exp (m * (2 * (log m+B) + 0 + C)) := by
  intro h B C
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hD : (1:ℝ) ≤ (N / m : ℕ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) (NeZero.pos m)
  have hn : b ≠ 0 := fun he => hb (by rw [he]; rfl)
  have hk : 0 < ‖b‖ * min 1 |b.im| :=
    mul_pos (norm_pos_iff.mpr hn) (lt_min one_pos (abs_pos.mpr hb))
  refine rect_sampling hm H τ b (log m) B ((Fintype.card Idx : ℝ) * N * ‖h‖) C
    (by rw [Real.exp_log (by linarith : 0 < (m:ℝ))]) (Real.log_nonneg hm1)
    (abs_nonneg _) (by positivity) (add_nonneg (Real.log_nonneg hN)
      (Real.log_nonneg (by simp))) ?_ (latticeNode_norm_le h) ?_
  · unfold C
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < (N:ℝ)), Real.exp_log (by positivity)]
    linarith
  · rw [mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left hk.le hD)
    exact (Real.exp_le_exp.mpr (neg_abs_le _)).trans_eq (Real.exp_log hk)
#print axioms rect_norms
end Q484.Tensor

