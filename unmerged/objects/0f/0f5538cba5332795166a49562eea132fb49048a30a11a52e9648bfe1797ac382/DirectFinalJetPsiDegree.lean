import Q484.PositiveSection.ZeroSpecialize
namespace Q484.Signed.Direct
open MvPolynomial

theorem finalJetPsi_degree {V X J F : Type} [Fintype V] [Fintype X] [Fintype J] [Field F]
    (P : MvPolynomial (V ⊕ X ⊕ Unit ⊕ (J × Bool)) F) {A : ℕ} (hd : P.totalDegree ≤ A)
    (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) (hm : m ∈ P.support) :
    (monomial (Finsupp.equivFunOnFinite.symm (fun v : V => m (.inl v))) (1:F)).totalDegree ≤ A ∧
    (monomial (Finsupp.equivFunOnFinite.symm (fun x : X => m (.inr (.inl x)))) (P.coeff m)).totalDegree ≤ A := by
  have h : m.sum (fun _ v => v) ≤ A := (le_totalDegree hm).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  constructor
  · refine (totalDegree_monomial_le _ _).trans ?_
    change (Finsupp.equivFunOnFinite.symm (fun v : V => m (.inl v))).sum (fun _ v => v) ≤ A
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (Nat.le_add_right _ _).trans h
  · refine (totalDegree_monomial_le _ _).trans ?_
    change (Finsupp.equivFunOnFinite.symm (fun x : X => m (.inr (.inl x)))).sum (fun _ v => v) ≤ A
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans h)

#print axioms finalJetPsi_degree
end Q484.Signed.Direct
