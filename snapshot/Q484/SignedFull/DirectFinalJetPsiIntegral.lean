import Q484.SignedFull.DirectFinalJetPsiEval
import Q484.CrystalFull.JetHeight
import Q484.HeightFull.ChosenIdealClear

namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.HeightGrid NumberField MvPolynomial
variable {V X J F : Type} [Field F]

theorem finalJetPsiEll_integral [Fintype X]
    {P : MvPolynomial (V ⊕ X ⊕ Unit ⊕ (J × Bool)) F} {b₀ : ℕ}
    (hp : C (b₀ : F) * P ∈ jetIntegral _ (integralClosure ℤ F).toSubring)
    (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) :
    C (b₀ : F) * monomial (finalJetPsiEll m) (P.coeff m) ∈
      jetIntegral _ (integralClosure ℤ F).toSubring := by
  classical
  intro k
  have h := hp m
  rw [coeff_C_mul] at h
  rw [coeff_C_mul,coeff_monomial]
  split
  · exact h
  · rw [mul_zero]; exact Subring.zero_mem _

theorem finalJetPsiMark_integral [Fintype V]
    (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) :
    monomial (finalJetPsiMark m) (1 : F) ∈ jetIntegral _ (integralClosure ℤ F).toSubring := by
  classical
  intro k
  rw [coeff_monomial]
  split
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem finalJetPsiMark_clear [NumberField F] [Fintype V]
    (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) :
    gridIdealClear ⊤ (monomial (finalJetPsiMark m) (1 : F)) := by
  classical
  intro k a _
  rw [coeff_monomial]
  split
  · exact ⟨a, mul_one _⟩
  · exact ⟨0, by simp⟩

#print axioms finalJetPsiEll_integral
#print axioms finalJetPsiMark_integral
#print axioms finalJetPsiMark_clear
end Q484.Signed.Direct
