import Q484.HeightFull.VectorCoefficientsUniform
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Real
open scoped Classical
set_option maxHeartbeats 1000000
theorem markedFiniteSum {I : Type} [Fintype I] (M : I → ℕ) (d : I → ℝ) (P T : ℕ)
    (hM : ∀ i, 0 < M i) (hd : ∀ i, 0 ≤ d i) (hP : 0 < P) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ B*(1+log n)) ∧
      ∀ (v : FinitePlace F) (i : I),
      let L := fun b : ℕ => log ((v (b:F))⁻¹)
      L (M i) + d i * (3*(2*L n) + 2*L P + (L (M i) + L n)) + L T ≤ g v := by
  let C := fun i => log (M i) + d i * (2*log P + log (M i) + 7)
  have hm (i : I) : 0 ≤ log (M i) := log_nonneg (by exact_mod_cast hM i)
  have hp : 0 ≤ log P := log_nonneg (by exact_mod_cast hP)
  have ht : 0 ≤ log T := log_nonneg (by exact_mod_cast hT)
  have hc (i : I) : 0 ≤ C i := by unfold C; have := hd i; have := hm i; positivity
  refine ⟨(∑ i, C i) + log T,add_nonneg (Finset.sum_nonneg fun i _ => hc i) ht,?_⟩
  intro F _ _ n hn
  let L := fun (v : FinitePlace F) (b : ℕ) => log ((v (b:F))⁻¹)
  let f := fun (i : I) (v : FinitePlace F) => L v (M i) +
    d i * (3*(2*L v n) + 2*L v P + (L v (M i) + L v n))
  have hl (v : FinitePlace F) (b : ℕ) : 0 ≤ L v b := integerLog_nonneg b v
  have hf (v : FinitePlace F) (i : I) : 0 ≤ f i v := by
    unfold f
    have := hl v n
    have := hl v P
    have := hl v (M i)
    have := hd i
    positivity
  refine ⟨fun v => (∑ i, f i v) + L v T,fun v =>
    add_nonneg (Finset.sum_nonneg fun i _ => hf v i) (hl v T),?_,fun v i =>
    add_le_add (Finset.single_le_sum (f:=fun j => f j v) (fun j _ => hf v j) (Finset.mem_univ i)) le_rfl⟩
  intro s
  have hn' : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  unfold coefficientCost
  simp only [mul_zero,Finset.sum_const_zero,add_zero,add_div,Finset.sum_add_distrib,Finset.sum_div]
  rw [add_mul,Finset.sum_mul]
  apply add_le_add
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold f
    simp only [add_div,mul_div_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    have hh (b : ℕ) (hb : 0 < b) : (∑ v ∈ s, L v b / Module.finrank ℚ F) ≤ log b :=
      integerCost_le b hb s
    refine (add_le_add (hh (M i) (hM i)) (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hh n hn) (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left (hh P hP) (by norm_num : (0:ℝ) ≤ 2)))
        (add_le_add (hh (M i) (hM i)) (hh n hn))) (hd i))).trans ?_
    unfold C
    have := hm i
    linarith only [mul_nonneg (hm i) hn',mul_nonneg (hd i) (by positivity : 0 ≤ 7 + (2*log P + log (M i))*log n)]
  · exact (integerCost_le T hT s).trans (le_mul_of_one_le_right ht (by linarith))
#print axioms markedFiniteSum
end Q484.HeightFull


