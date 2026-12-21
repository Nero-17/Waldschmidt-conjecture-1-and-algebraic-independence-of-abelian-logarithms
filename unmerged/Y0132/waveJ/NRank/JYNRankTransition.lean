import Mathlib
namespace Q484.JUNRankGram
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
theorem trace_transition (t : K) (m n : ℕ)
    (x x' y y' : L) (hx : x' = (t ^ m) • x) (hy : y' = (t ^ n) • y) :
    Algebra.trace K L (x' * y') = t ^ (m + n) * Algebra.trace K L (x * y) := by
  rw [hx, hy, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, pow_add, mul_assoc]
theorem trace_gram_transition (t : K) (a : ℕ)
    (b b' : ι → L) (hb : ∀ i, b' i = (t ^ a) • b i) (i j : ι) :
    Algebra.trace K L (b' i * b' j) = t ^ (2 * a) * Algebra.trace K L (b i * b j) := by
  rw [two_mul]
  exact trace_transition t a a _ _ _ _ (hb i) (hb j)
end Q484.JUNRankGram
