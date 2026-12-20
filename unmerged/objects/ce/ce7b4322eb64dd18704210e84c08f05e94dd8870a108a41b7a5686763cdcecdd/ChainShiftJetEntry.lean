import Q484.SingleCrystal.ChainShiftJetGeometry
import Q484.MixedFull.ProductJet
namespace Q484.HeightFull
open Q484.Arch Q484.Local Q484.Smooth Q484.Mixed Q484.Readout
open scoped Classical
variable {Y F U : Type} [AddCommGroup Y] [Fintype Y] [DecidableEq Y] [Field F] {n J : ℕ}

theorem chainShiftJetEntry (a : U → Y → (Fin n → ℕ) → F) (u : Option U)
    (i j : JetIndex n J × Multiplicative Y) :
    let letters := fun w => productJet J (fun y : Multiplicative Y => a w y.toAdd)
    let z := Option.elim u 1 letters i j
    z = 0 ∨ i.2 = j.2 ∧ (z = 1 ∨ ∃ w k, (∑ t,k t) ≤ J ∧ a w i.2.toAdd k = z) := by
  intro letters z
  cases u with
  | none =>
    by_cases h : i = j
    · subst j
      exact Or.inr ⟨rfl,Or.inl (Matrix.one_apply_eq _)⟩
    · exact Or.inl (Matrix.one_apply_ne h)
  | some u =>
    simp only [z,Option.elim,letters,productJet,shiftedJet,Matrix.of_apply,globalJetOrder,Equiv.coe_fn_mk]
    simp only [Equiv.Perm.one_apply]
    by_cases h : i.2 = j.2 ∧ j.1.val ≤ i.1.val
    · refine Or.inr ⟨h.1,Or.inr ⟨u, i.1.val-j.1.val,?_,?_⟩⟩
      exact (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans
        ((Nat.le_succ _).trans i.1.property)
      exact (congrArg (fun y : Multiplicative Y => a u y.toAdd (i.1.val-j.1.val)) h.1).trans (if_pos h).symm
    · exact Or.inl (if_neg h)
#print axioms chainShiftJetEntry
end Q484.HeightFull
