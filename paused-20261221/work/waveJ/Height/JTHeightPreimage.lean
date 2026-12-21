import JMHeightClosed
open AlgebraicGeometry MvPolynomial
namespace Q484.Height.SegreChart
variable {I J : Type} (K : Type) [Field K] (a : I) (b : J) [DecidableEq I] [DecidableEq J]
set_option backward.isDefEq.respectTransparency false in
theorem chartSpec_preimage_X (ij : {ij : I × J // ij ≠ (a,b)}) :
    (chartSpec K a b) ⁻¹' (SetLike.coe (PrimeSpectrum.basicOpen (X ij : MvPolynomial _ K))) =
      (SetLike.coe (PrimeSpectrum.basicOpen (if hi : ij.val.1 = a then 1 else X (Sum.inl ⟨ij.val.1, hi⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K))) ∩
      (SetLike.coe (PrimeSpectrum.basicOpen (if hj : ij.val.2 = b then 1 else X (Sum.inr ⟨ij.val.2, hj⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K))) := by
  change (SetLike.coe (PrimeSpectrum.basicOpen (chartMap K a b (X ij)))) = _
  rw [chartMap, aeval_X, PrimeSpectrum.basicOpen_mul]
  <;> rfl
end Q484.Height.SegreChart
