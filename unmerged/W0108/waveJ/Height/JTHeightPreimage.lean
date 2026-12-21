import JMHeightClosed
open AlgebraicGeometry MvPolynomial
namespace Q484.Height.SegreChart
variable {I J : Type} (K : Type) [Field K] (a : I) (b : J) [DecidableEq I] [DecidableEq J]
theorem chartSpec_preimage_X (ij : {ij : I × J // ij ≠ (a,b)}) :
    (chartSpec K a b) ⁻¹' (PrimeSpectrum.basicOpen (X ij : MvPolynomial _ K) : Set _) =
      (PrimeSpectrum.basicOpen (if hi : ij.val.1 = a then 1 else X (Sum.inl ⟨ij.val.1, hi⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K) : Set _) ∩
      (PrimeSpectrum.basicOpen (if hj : ij.val.2 = b then 1 else X (Sum.inr ⟨ij.val.2, hj⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K) : Set _) := by
  change (PrimeSpectrum.basicOpen (chartMap K a b (X ij)) : Set _) = _
  rw [chartMap, aeval_X, PrimeSpectrum.basicOpen_mul]
  <;> rfl
end Q484.Height.SegreChart
