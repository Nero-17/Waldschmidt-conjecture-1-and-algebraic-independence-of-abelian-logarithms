import Q484.SignedFull.DirectPsiLayerDegree
import Q484.SignedFull.DirectPsiShift

namespace Q484.Signed.Direct
open Q484.HeightGrid MvPolynomial
variable {I J F V : Type} [Field F]
set_option maxHeartbeats 500000

theorem directPsiPartial_degree (j : V) (P : MvPolynomial V F) {h : ℕ}
    (hp : P.totalDegree ≤ h+1) : (pderiv j P).totalDegree ≤ h := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [pderiv_monomial]
  by_cases hz : m j = 0
  · simp [hz]
  have he : Finsupp.single j 1 ≤ m := by
    intro i
    by_cases hi : j = i
    · subst i; simpa using Nat.one_le_iff_ne_zero.mpr hz
    · simp [Finsupp.single_apply,hi]
  have hh : m.degree ≤ h+1 := (le_totalDegree hm).trans hp
  have hsub : (m - Finsupp.single j 1).degree + 1 = m.degree := by
    calc
      _ = (m - Finsupp.single j 1 + Finsupp.single j 1).degree := by
          rw [map_add,Finsupp.degree_single]
      _ = m.degree := by rw [tsub_add_cancel_of_le he]
  exact (totalDegree_monomial_le _ _).trans (Nat.le_of_succ_le_succ (hsub.le.trans hh))

theorem directPsiDeriv_degree (g₂ : F) (i : I) (r : Fin 3) (h : ℕ) :
    (directPsiDeriv (J:=J) g₂ i r h).totalDegree ≤ h+1 := by
  unfold directPsiDeriv
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    simp only [directPsiDz,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (by simp : (X (directPsiAxis (J:=J) i 1) :
        MvPolynomial (ChosenGenerator I J) F).totalDegree ≤ 1) (directPsiPartial_degree _ _ ih)).trans (by omega))
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (by simp : (X (directPsiAxis (J:=J) i 2) :
        MvPolynomial (ChosenGenerator I J) F).totalDegree ≤ 1) (directPsiPartial_degree _ _ ih)).trans (by omega))
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add (b:=2) ?_ (directPsiPartial_degree _ _ ih)).trans (by omega))
      refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      rw [← map_ofNat (C : F →+* MvPolynomial (ChosenGenerator I J) F)]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact (totalDegree_mul _ _).trans (by simp))

private theorem shiftCoeff_degree {A : Type} (a b : MvPolynomial A F) (z t : V) (r : Fin 3)
    (h : ℕ) (m : V →₀ ℕ) (ha : a.totalDegree ≤ 2*h+1) (hb : b.totalDegree ≤ 1) :
    ((C a * X z ^ h + if h = 1 ∧ r = 0 then C b * X t else 0).coeff m).totalDegree ≤ 2*h+1 := by
  classical
  change ((C a * X z ^ h).coeff m +
    (if h = 1 ∧ r = 0 then C b * X t else 0).coeff m).totalDegree ≤ _
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [coeff_C_mul,coeff_X_pow]
    split <;> simp [ha]
  · split
    · rw [coeff_C_mul,coeff_X]
      split
      · rw [mul_one]; omega
      · simp
    · simp

theorem directPsiShift_degree (n₀ : ℕ) (g₂ : F) (i : I) (r : Fin 3) :
    PsiLayerDegree (directPsiShift (J:=J) n₀ g₂ i r) 2 1 := by
  intro h m
  rw [directPsiShift,PowerSeries.coeff_mk]
  have hX : (C (n₀:F) * X (.inl ()) : MvPolynomial (ChosenGenerator I J) F).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]; exact le_rfl)
  refine shiftCoeff_degree _ _ _ _ _ _ _ ?_ hX
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_C _).le (directPsiDeriv_degree g₂ i r h)))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left h hX))).trans ?_)
  omega

#print axioms directPsiShift_degree
end Q484.Signed.Direct
