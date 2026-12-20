import Q484.HeightFull.ChosenGridAct
namespace Q484.Height
open Q484.Upper Q484.Crystal
noncomputable section
variable {I : Type} [LinearOrder I] {d N : ℕ} [NeZero N]

def chosenActualShear (t : TorsionCoords I N) : CoordinateAut (Col I (PairIndex I)) N :=
  let f : MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N) :=
    { toFun := fun x => (x.1, x.2 + x.1 • t)
      invFun := fun x => (x.1, x.2 - x.1 • t)
      left_inv := fun x => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun x => Prod.ext rfl (sub_add_cancel _ _)
      map_add' := by
        intro x y
        refine Prod.ext rfl ?_
        change x.2 + y.2 + (x.1 + y.1) • t = x.2 + x.1 • t + (y.2 + y.1 • t)
        rw [add_smul]
        abel
      map_smul' := by
        intro a x
        refine Prod.ext rfl ?_
        change a • x.2 + (a * x.1) • t = a • (x.2 + x.1 • t)
        rw [smul_add,mul_smul] }
  (columnSplit I N).trans ((f.prodCongr (LinearEquiv.refl (ZMod N) (PureCopies (ZMod N)))).trans
    (columnSplit I N).symm)

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d ≃ Col I (PairIndex I))
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem chosenActualShift {V E : Type} [AddCommGroup E]
    (basis : killedBy N E ≃+ TorsionCoords I N) (t : V → killedBy N E) :
    ∃ shift : V → Equiv.Perm G,
      (∀ v, ∃ T : CoordinateAut (Col I (PairIndex I)) N, shift v = orbitGridPerm ix T) ∧
      ∀ v (y : G),
        let z := columnSplit I N (y.toAdd ∘ ix.symm)
        let w := columnSplit I N ((shift v y).toAdd ∘ ix.symm)
        w.1.1 = z.1.1 ∧ w.2 = z.2 ∧
        (basis.symm w.1.2).val = (basis.symm z.1.2).val + z.1.1.val • (t v).val := by
  refine ⟨fun v => orbitGridPerm ix (chosenActualShear (basis (t v))),
    fun v => ⟨_,rfl⟩,?_⟩
  intro v y z w
  have hw : w = ((z.1.1, z.1.2 + z.1.1 • basis (t v)), z.2) := by
    unfold w
    rw [chosenGridColumns]
    unfold chosenActualShear
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [hw]
  refine ⟨rfl,rfl,?_⟩
  change (basis.symm (z.1.2 + z.1.1 • basis (t v))).val = _
  have hs : z.1.1 • basis (t v) = z.1.1.val • basis (t v) := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod N),ZMod.natCast_zmod_val]
  rw [hs,map_add,map_nsmul,basis.symm_apply_apply]
  rfl

#print axioms chosenActualShift
end
end Q484.Height
