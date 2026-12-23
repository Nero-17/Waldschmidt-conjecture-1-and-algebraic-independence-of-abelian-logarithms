import N49JointEntrySelection
import N49RawMinRows
import N49SharedPlaneDimension

namespace Q484.Curve
open Module

-- N49Incidence, general-point step (4635–4646): supply x and indep for the
-- logarithm family, select from its common factor basis, w j = mᵢ nᵢ,
-- and the actual repeated decomposition B,e. Identify W with L_p via hW.
theorem n49SelectedFamilyDefect {F L J S E : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup E] [Module L E] [Fintype J]
    (w a : J → ℕ) (x : S → L) (indep : AlgebraicIndependent F x)
    (select : (Σ j, Fin (w j) × Fin (a j)) ↪ S)
    (B : J → Type*) [∀ j, Fintype (B j)]
    (e : E ≃ₗ[L] (∀ j, B j → Fin (a j) → L)) :
    ∃ (M : ∀ j, Matrix (Fin (w j)) (Fin (a j)) L)
      (P : ∀ j, Submodule L (Fin (a j) → L)) (W : Submodule L E),
      (∀ j r c, M j r c = x (select ⟨j,r,c⟩)) ∧
      AlgebraicIndependent F (fun u : Σ j, Fin (w j) × Fin (a j) =>
        M u.1 u.2.1 u.2.2) ∧
      (∀ j, P j = Submodule.span L (Set.range fun i => M j i)) ∧
      (∀ j, finrank L (P j) = min (a j) (w j)) ∧
      (∀ y, y ∈ W ↔ ∀ j b, e y j b ∈ P j) ∧
      finrank L (E ⧸ W) = (∑ j, Fintype.card (B j) * (a j - w j)) ∧
      (W = ⊤ ↔ ∀ j, Nonempty (B j) → a j ≤ w j) := by
  classical
  letI : FiniteDimensional L E := FiniteDimensional.of_injective e.toLinearMap e.injective
  obtain ⟨M, entries, joint, _⟩ := n49JointEntrySelection w a x indep select
  let P := fun j => Submodule.span L (Set.range fun i => M j i)
  have dim (j : J) : finrank L (P j) = min (a j) (w j) := by
    obtain ⟨li, span⟩ := n49RawMinRows a w M joint j
    unfold P
    rw [← span, finrank_span_eq_card li, Fintype.card_fin]
  obtain ⟨W,hW,dW⟩ := n49SharedPlaneDimension B a (fun j => min (a j) (w j)) e P dim
  refine ⟨M,P,W,entries,joint,fun _ => rfl,dim,hW,?_,?_⟩
  all_goals
    have amb : finrank L E = ∑ j, Fintype.card (B j) * a j := by
      rw [e.finrank_eq, Module.finrank_pi_fintype]
      apply Finset.sum_congr rfl
      intro j _
      rw [Module.finrank_pi_fintype]
      simp
    let f := fun j => Fintype.card (B j) * (a j - w j)
    have total : (∑ j, f j) + finrank L W = finrank L E := by
      rw [amb, dW, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      rw [← Nat.mul_add, show a j - w j + min (a j) (w j) = a j by omega]
  · exact Nat.add_right_cancel (W.finrank_quotient_add_finrank.trans total.symm)
  · rw [Submodule.eq_top_iff_finrank_eq]
    constructor
    · intro h j hj
      have zero : (∑ i, f i) = 0 := by omega
      have le : f j ≤ ∑ i, f i :=
        Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hz : f j = 0 := by omega
      exact Nat.sub_eq_zero_iff_le.mp ((Nat.mul_eq_zero.mp hz).resolve_left
        (Fintype.card_pos_iff.mpr hj).ne')
    · intro h
      have zero : (∑ j, f j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : Nonempty (B j)
        · simp [f, Nat.sub_eq_zero_of_le (h j hj)]
        · have hc : Fintype.card (B j) = 0 := Nat.eq_zero_of_not_pos
            (fun hp => hj (Fintype.card_pos_iff.mp hp))
          simp [f, hc]
      omega

#print axioms n49SelectedFamilyDefect
end Q484.Curve
