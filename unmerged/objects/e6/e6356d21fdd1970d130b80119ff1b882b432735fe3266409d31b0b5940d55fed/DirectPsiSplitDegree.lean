import Q484.SignedFull.DirectPsiSplit
import Q484.CrystalFull.JetHeight
import Q484.HeightFull.ChosenIdealClear

namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.HeightGrid NumberField MvPolynomial
variable {I J F : Type} [Field F] [Fintype I] [Fintype J]

theorem psiSplit_degree (q : MvPolynomial (ChosenGenerator I J) F)
    (m : ChosenGenerator I J →₀ ℕ) (hm : m ∈ q.support) :
    (psiMovingPoly q m).totalDegree + (psiFixedPoly F m).totalDegree ≤ q.totalDegree := by
  unfold psiMovingPoly psiFixedPoly
  refine (Nat.add_le_add (totalDegree_monomial_le _ _) (totalDegree_monomial_le _ _)).trans
    (le_trans ?_ (le_totalDegree hm))
  change (psiMovingIndex m).sum (fun _ v => v) + (psiFixedIndex m).sum (fun _ v => v) ≤
    m.sum (fun _ v => v)
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), ← Equiv.sum_comp (psiSplitEquiv I J) (fun i => m i),
    Fintype.sum_sum_type (fun i => m (psiSplitEquiv I J i))]
  all_goals rfl

theorem psiSplit_degrees (q : MvPolynomial (ChosenGenerator I J) F)
    (m : ChosenGenerator I J →₀ ℕ) (hm : m ∈ q.support) :
    (psiMovingPoly q m).totalDegree ≤ q.totalDegree ∧
    (psiFixedPoly F m).totalDegree ≤ q.totalDegree :=
  ⟨(Nat.le_add_right _ _).trans (psiSplit_degree q m hm),
   (Nat.le_add_left _ _).trans (psiSplit_degree q m hm)⟩

theorem psiMovingPoly_integral {q : MvPolynomial (ChosenGenerator I J) F} {b : ℕ}
    (hq : C (b : F) * q ∈ jetIntegral _ (integralClosure ℤ F).toSubring)
    (m : ChosenGenerator I J →₀ ℕ) :
    C (b : F) * psiMovingPoly q m ∈ jetIntegral _ (integralClosure ℤ F).toSubring := by
  classical
  intro k
  have h := hq m
  rw [coeff_C_mul] at h
  rw [psiMovingPoly, coeff_C_mul, coeff_monomial]
  split
  · exact h
  · rw [mul_zero]; exact Subring.zero_mem _

theorem psiFixedPoly_integral (F : Type) [Field F] (m : ChosenGenerator I J →₀ ℕ) :
    psiFixedPoly F m ∈ jetIntegral _ (integralClosure ℤ F).toSubring := by
  classical
  intro k
  rw [psiFixedPoly,coeff_monomial]
  split
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem psiMovingPoly_clear [NumberField F] {q : MvPolynomial (ChosenGenerator I J) F}
    {D : Ideal (𝓞 F)} (hq : gridIdealClear D q) (m : ChosenGenerator I J →₀ ℕ) :
    gridIdealClear D (psiMovingPoly q m) := by
  classical
  intro k a ha
  rw [psiMovingPoly,coeff_monomial]
  split
  · exact hq m a ha
  · exact ⟨0, by simp⟩

theorem psiFixedPoly_clear (F : Type) [Field F] [NumberField F] (m : ChosenGenerator I J →₀ ℕ) :
    gridIdealClear ⊤ (psiFixedPoly F m) := by
  classical
  intro k a _
  rw [psiFixedPoly,coeff_monomial]
  split
  · exact ⟨a, mul_one _⟩
  · exact ⟨0, by simp⟩

#print axioms psiSplit_degrees
#print axioms psiMovingPoly_integral
#print axioms psiFixedPoly_integral
#print axioms psiMovingPoly_clear
#print axioms psiFixedPoly_clear
end Q484.Signed.Direct


