import Q484.Mixed.Etale
namespace Q484.Mixed
open IntermediateField

theorem u11Degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    {N t : ℕ} (hN : 0 < N) (a : Fin t → K) (x : Fin t → L)
    (hx : ∀ i, x i ^ N = algebraMap K L (a i)) :
    let tower := fun s : Finset (Fin t) => IntermediateField.adjoin K (x '' (s : Set (Fin t)))
    (∀ s, FiniteDimensional K (tower s) ∧ Module.finrank K (tower s) ≤ N ^ s.card) ∧
    (∀ s i, Module.finrank K (tower (insert i s)) ≤ N * Module.finrank K (tower s)) ∧
    FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) ∧
    Module.finrank K (IntermediateField.adjoin K (Set.range x)) ≤ N ^ t := by
  intro tower
  have step (s : Finset (Fin t)) (i : Fin t) [FiniteDimensional K (tower s)] :
      FiniteDimensional K (tower (insert i s)) ∧
      Module.finrank K (tower (insert i s)) ≤ N * Module.finrank K (tower s) := by
    have he : tower (insert i s) = IntermediateField.adjoin K ({x i} : Set L) ⊔ tower s := by
      unfold tower
      rw [Finset.coe_insert,Set.image_insert_eq,← Set.singleton_union,IntermediateField.adjoin_union]
    rw [he]
    obtain ⟨hi,di⟩ := adjoin_nthRoot_degree hN (hx i)
    exact ⟨IntermediateField.finiteDimensional_sup _ _,
      (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ di)⟩
  have bound (s : Finset (Fin t)) :
      FiniteDimensional K (tower s) ∧ Module.finrank K (tower s) ≤ N ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      unfold tower
      rw [Finset.coe_empty,Set.image_empty,IntermediateField.adjoin_empty,
        IntermediateField.finrank_bot,Finset.card_empty,pow_zero]
      exact ⟨(IntermediateField.botEquiv K L).symm.toLinearEquiv.finiteDimensional,le_rfl⟩
    | @insert i s his ih =>
      letI := ih.1
      have h := step s i
      rw [Finset.card_insert_of_notMem his,pow_succ']
      exact ⟨h.1,h.2.trans (Nat.mul_le_mul_left _ ih.2)⟩
  refine ⟨bound,?_,adjoin_nthRoots_degree hN a x hx⟩
  intro s i
  letI := (bound s).1
  exact (step s i).2
#print axioms u11Degree
end Q484.Mixed
