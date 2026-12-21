import JResumeAppActualErrors
namespace Q484.JAppHetero
open Real

theorem discardedNetworkSum {l ε A R u : ℝ} (n b q : ℕ)
    (huq : 0 ≤ u * q - (1-u) * b) (he : 0 ≤ ε)
    (h : A / 2 + (n : ℝ) * (logb 2 (1 + 3 * ε) - l) ≤ -R)
    {I : Type} (s : Finset I) (j : I → ℕ) (c z g : I → ℤ)
    (hj : ∀ i ∈ s, j i ≤ n) (hu : ∀ i ∈ s, u * n < (j i : ℝ)) :
    (2 : ℝ) ^ (A / 2) *
      (∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => l * n < (k : ℝ)),
        ε ^ k * (1 + ε) ^ (n-k) * (n.choose k : ℝ)) ≤ (2 : ℝ) ^ (-R) ∧
    ∃ a : ℤ, (∑ i ∈ s, (c i : ℝ) * (((2 : ℝ)^q * g i)^(j i) *
      ((z i : ℝ) / 2^b)^(n-j i))) =
        2 ^ ⌈(u * q - (1-u) * b) * n⌉₊ * (a : ℝ) := by
  classical
  obtain ⟨ht,hd⟩ := two_error_budget n b q huq he h
  have hex := fun i (hi : i ∈ s) => hd (j i) (hj i hi) (hu i hi) (z i) (g i)
  choose! a ha using hex
  refine ⟨ht, ∑ i ∈ s, c i * a i, ?_⟩
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ha i hi, Int.cast_mul]
  ring

end Q484.JAppHetero