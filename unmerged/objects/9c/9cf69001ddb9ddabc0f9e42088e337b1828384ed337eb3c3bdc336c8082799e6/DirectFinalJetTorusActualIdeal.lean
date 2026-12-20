import Q484.SignedFull.DirectFinalJetTorus
import Q484.SignedFull.DirectFinalJetTorusIdeal
import Q484.SignedFull.DirectFinalJetCost

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.HeightGrid Q484.Readout Q484.Smooth NumberField MvPolynomial
variable {I J S F : Type} [Field F] [NumberField F] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)
    (hχ : ∀ i, gridIdealClear ⊤ (χ i)) (hq : ∀ i, gridIdealClear ⊤ (q₀ i))

include hχ hq
theorem finalJetTorusWeight_integral (i : Fin n) :
    gridIdealClear ⊤ (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i) := by
  refine gridIdealClear.sum _ _ _ fun t _ => torusIntMul _ ?_
  exact finalJetMatrix_integral curve u₀ n₀ row col χ q₀ hχ hq _ _

theorem finalJetTorusPolynomial_ideal (ρ : J → Fˣ) (k : Fin n → ℕ)
    {D : Ideal (𝓞 F)} {M : ℕ} (hρ : IdealClears D (∏ t, (ρ t : F)^a t)) (hk : ∑ i, k i ≤ M) :
    gridIdealClear (D * factorialIdeal M)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k) := by
  have hp := torusWeightProduct_ideal _ k
    (finalJetTorusWeight_integral curve u₀ n₀ row col χ q₀ e a hχ hq) hk
  rw [show (⊤ : Ideal (𝓞 F)) = 1 from rfl,one_pow,one_mul] at hp
  exact (gridIdealClear.of_scalar hρ).mul hp

theorem finalJetTorusPolynomial_roots (ρ : J → Fˣ) (k : Fin n → ℕ)
    {N M : ℕ} (hN : N ≠ 0) (hρ : ∀ t, (ρ t : F)^N = 1) (hk : ∑ i, k i ≤ M) :
    gridIdealClear (factorialIdeal M)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k) := by
  simpa using finalJetTorusPolynomial_ideal curve u₀ n₀ row col χ q₀ e a hχ hq ρ k
    (torusRootsClear hN ρ hρ a) hk

#print axioms finalJetTorusWeight_integral
#print axioms finalJetTorusPolynomial_ideal
#print axioms finalJetTorusPolynomial_roots
end Q484.Signed.Direct
