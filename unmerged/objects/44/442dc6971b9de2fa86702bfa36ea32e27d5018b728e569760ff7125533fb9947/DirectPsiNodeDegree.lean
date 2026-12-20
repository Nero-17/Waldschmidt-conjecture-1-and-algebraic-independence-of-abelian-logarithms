import Q484.HeightFull.ChosenPsiJet
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
variable {F A T I J : Type} [Field F]

theorem psiNodeDegree (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (small : I → F) (cut : ℕ)
    (node : MarkParam I J → F) {D₁ : ℕ}
    (hq : ∀ h ≤ cut, ∀ t ∈ terms h, (q h t).totalDegree ≤ D₁) :
    (MvPolynomial.map (eval node) (chosenPsiCut terms q index small cut)).totalDegree ≤ D₁ := by
  rw [chosenPsiCut,map_sum]
  refine totalDegree_finsetSum_le fun h hh => ?_
  rw [map_sum]
  refine totalDegree_finsetSum_le fun t ht => ?_
  have hid : (eval node).comp (C : F →+* MvPolynomial (MarkParam I J) F) = RingHom.id F := by
    ext x
    exact eval_C
  rw [map_mul,map_C,MvPolynomial.map_map,hid,MvPolynomial.map_id]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact hq h (Nat.le_of_lt_succ (Finset.mem_range.mp hh)) t ht

#print axioms psiNodeDegree
end Q484.Signed.Direct
