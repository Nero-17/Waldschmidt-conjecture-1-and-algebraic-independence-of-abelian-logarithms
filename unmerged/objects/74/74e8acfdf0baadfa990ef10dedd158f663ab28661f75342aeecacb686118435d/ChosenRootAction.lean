import Q484.HeightFull.ChosenPureAction
namespace Q484.HeightGrid
open Q484.Height
noncomputable section
variable {L F : Type} [Field L] [Field F] [Algebra L F] {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (g : F ≃ₐ[L] F)

def chosenRootAuto : killedBy N (Additive Fˣ) ≃+ killedBy N (Additive Fˣ) where
  toFun := torsionProjection N (Units.map g.toMonoidHom).toAdditive
  invFun := torsionProjection N (Units.map g.symm.toMonoidHom).toAdditive
  left_inv x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    exact g.symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    exact g.apply_symm_apply _
  map_add' := map_add _

def chosenRootAction : ZMod N ≃+ ZMod N :=
  root.trans ((chosenRootAuto g).trans root.symm)

theorem chosenRootAction_spec (a : ZMod N) :
    g ((root a).val.toMul : F) = ((root (chosenRootAction root g a)).val.toMul : F) := by
  unfold chosenRootAction
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,root.apply_symm_apply]
  rfl
#print axioms chosenRootAction_spec
end
end Q484.HeightGrid
