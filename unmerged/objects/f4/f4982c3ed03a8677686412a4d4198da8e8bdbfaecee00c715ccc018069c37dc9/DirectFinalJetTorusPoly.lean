import Q484.SignedFull.DirectFinalJetTorus

namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal Q484.Mixed MvPolynomial
noncomputable section
variable {I J S F K : Type} [Field F] [Field K] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)
theorem finalJetTorusWeight_degree
    (hχ : ∀ i, (χ i).totalDegree ≤ 1) (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (i : Fin n) : (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i).totalDegree ≤ 1 := by
  have hs (j : Col I J) :
      ((Pi.single (e i) 1 : Col I J → MvPolynomial (FinalParam I J S) F) j).totalDegree = 0 := by
    by_cases h : j = e i <;> simp [Pi.single_apply,h]
  unfold finalJetTorusWeight
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  simp only [finalJetMatrix,Matrix.of_apply,transportedJet]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp [hs]
      · exact (totalDegree_mul _ _).trans (by rw [hs,add_zero]; exact hχ _)
    · exact (totalDegree_mul _ _).trans (by rw [hs,add_zero]; exact hq _)
  · refine (totalDegree_mul _ _).trans ?_
    have h := totalDegree_mul (n₀ : MvPolynomial (FinalParam I J S) F)
      ((Pi.single (e i) 1 : Col I J → MvPolynomial (FinalParam I J S) F) .scalar)
    simp [hs] at h
    simp [h]

theorem finalJetTorusPolynomial_degree (ρ : J → Fˣ)
    (hχ : ∀ i, (χ i).totalDegree ≤ 1) (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    {L : ℕ} (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ L) :
    (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k).totalDegree ≤ L := by
  unfold finalJetTorusPolynomial
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hk)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,add_zero]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (k i)
    (finalJetTorusWeight_degree curve u₀ n₀ row col χ q₀ e a hχ hq i))

#print axioms finalJetTorusPolynomial_degree
end
end Q484.Signed.Direct
