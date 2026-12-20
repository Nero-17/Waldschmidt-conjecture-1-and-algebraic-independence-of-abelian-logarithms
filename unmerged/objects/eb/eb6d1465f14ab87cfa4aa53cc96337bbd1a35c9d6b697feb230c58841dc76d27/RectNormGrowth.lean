import Q484.Unnumbered.RectNorms
import Q484.Unnumbered.RectLatticeBudget
namespace Q484.Tensor
open Q484.Stopping Real
local notation "Idx" => Fin 3 × Fin 3
theorem rectNormGrowth (τ b : ℂ) (hb : b.im ≠ 0) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N)
      (H : ℤ) [Fintype (rectSubgroup hm H)], 1 ≤ log m → N ≤ m^d →
      let h := fun i : Idx => sepZ τ b i.1 i.2
      let S := rectSubgroup hm H
      let A := sampleJets (latticePair S) (latticeNode h) m
      ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * A = 1 ∧ A * T = 1 ∧ (∀ p f, ‖A p f‖ ≤ Real.exp (K * (m * log m))) ∧
        ∀ f p, ‖T f p‖ ≤ Real.exp (K * (m * log m)) := by
  let h := fun i : Idx => sepZ τ b i.1 i.2
  let B := |log (‖b‖ * min 1 |b.im|)|
  let C := log (1 + (Fintype.card Idx : ℝ) * ‖h‖)
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 ≤ C := Real.log_nonneg (by simp)
  refine ⟨2 + 2*B + d + C, by positivity, ?_⟩
  intro m N _ _ hm H _ hl hd
  obtain ⟨T,h₁,h₂,ha,ht⟩ := rect_norms hm H τ b hb
  have hn : log N ≤ (d:ℝ) * log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast NeZero.pos N) (by exact_mod_cast hd)
  have he : 2 * (log m+B) + 0 + (log N + C) ≤ (2+2*B+d+C)*log m := by
    nlinarith [mul_le_mul_of_nonneg_left hl hB, mul_le_mul_of_nonneg_left hl hC]
  refine ⟨T,h₁,h₂,fun p f => (ha p f).trans (Real.exp_le_exp.mpr ?_),
    fun f p => (ht f p).trans (Real.exp_le_exp.mpr ?_)⟩
  · rw [mul_left_comm (2+2*B+(d:ℝ)+C)]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith) he) (Nat.cast_nonneg m)
  · rw [mul_left_comm (2+2*B+(d:ℝ)+C)]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)
#print axioms rectNormGrowth
end Q484.Tensor
