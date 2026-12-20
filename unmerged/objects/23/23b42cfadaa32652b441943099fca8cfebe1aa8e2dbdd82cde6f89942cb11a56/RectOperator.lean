import Q484.Unnumbered.RectNormGrowth
import Q484.Unnumbered.RectSize
import Q484.Scales.Euclidean
namespace Q484.Tensor
open Q484.Stopping Real
local notation "Idx" => Fin 3 × Fin 3
private theorem rectAbsorb {m N d : ℕ} [NeZero m] [NeZero N]
    (hl : 1 ≤ log m) (hd : N ≤ m^d) (K : ℝ) :
    ((N^9 : ℕ) : ℝ) * ((N^9 : ℕ) : ℝ) * Real.exp (K * (m * log m)) ≤
      Real.exp ((K + 18*d) * (m * log m)) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have h : log N ≤ (d:ℝ) * (m * log m) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (show 0 ≤ log m by linarith) hm) (Nat.cast_nonneg d))
    rw [← Real.log_pow]
    exact Real.log_le_log hn (by exact_mod_cast hd)
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_exp]
  push_cast
  linarith

theorem rectOperator (τ b : ℂ) (hb : b.im ≠ 0) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N)
      (H : ℤ) [Fintype (rectSubgroup hm H)], 1 ≤ log m → N ≤ m^d →
      let h := fun i : Idx => sepZ τ b i.1 i.2
      let S := rectSubgroup hm H
      let A := sampleJets (latticePair S) (latticeNode h) m
      ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * A = 1 ∧ A * T = 1 ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (m := Multiplicative (Idx → ZMod N)) (n := Multiplicative S × Fin m) A‖ ≤ Real.exp (K * (m * log m)) ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Multiplicative (Idx → ZMod N)) (m := Multiplicative S × Fin m) T‖ ≤ Real.exp (K * (m * log m)) := by
  obtain ⟨K,hK,h⟩ := rectNormGrowth τ b hb d
  refine ⟨K+18*d,by positivity,?_⟩
  intro m N _ _ hm H _ hl hd
  obtain ⟨T,h₁,h₂,ha,ht⟩ := h hm H hl hd
  obtain ⟨hr,hc⟩ := rectSize hm H
  have a := Q484.Scales.euclidean_opNorm_le _ (Real.exp_pos _).le ha
  have t := Q484.Scales.euclidean_opNorm_le T (Real.exp_pos _).le ht
  rw [hr,hc] at a t
  exact ⟨T,h₁,h₂,a.trans (rectAbsorb hl hd K),t.trans (rectAbsorb hl hd K)⟩
#print axioms rectOperator
end Q484.Tensor
