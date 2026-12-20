import Q484.HeightFull.ChosenGeneratorPointGrid
import Q484.HeightFull.ChosenGeneratorRoot
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {I B Γ : Type} [LinearOrder I] [AddCommGroup B] [Group Γ] [DistribMulAction Γ B]
    {N : ℕ} [NeZero N] (β : killedBy N B ≃+ ZMod N × ZMod N)
    (g : Γ) (r : ZMod N ≃+ ZMod N)

def chosenPureColumn : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N) where
  toFun := pureColumn N β g
  invFun := pureColumn N β g⁻¹
  left_inv x := by
    change β (torsionTranslate N g⁻¹ (β.symm (β (torsionTranslate N g (β.symm x))))) = x
    rw [β.symm_apply_apply]
    exact (congrArg β (Subtype.ext (inv_smul_smul g (β.symm x).val))).trans (β.apply_symm_apply x)
  right_inv x := by
    change β (torsionTranslate N g (β.symm (β (torsionTranslate N g⁻¹ (β.symm x))))) = x
    rw [β.symm_apply_apply]
    exact (congrArg β (Subtype.ext (smul_inv_smul g (β.symm x).val))).trans (β.apply_symm_apply x)
  map_add' := map_add _

def chosenPureAction : CoordinateAut (Col I (PairIndex I)) N :=
  let f := (AddEquiv.piCongrRight (fun _ : I => chosenPureColumn β g)).prodCongr
    (AddEquiv.piCongrRight (fun _ : PairIndex I => r))
  let a := LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap N) f.bijective
  (columnSplit I N).trans ((((LinearEquiv.refl (ZMod N) (ZMod N)).prodCongr a).prodCongr
    (pureRepresentation N β g)).trans (columnSplit I N).symm)

theorem chosenPureAction_split (w : Col I (PairIndex I) → ZMod N) :
    let t := columnSplit I N w
    columnSplit I N (chosenPureAction β g r w) =
      ((t.1.1,fun i => pureColumn N β g (t.1.2.1 i),fun j => r (t.1.2.2 j)),
       pureRepresentation N β g t.2) := by
  unfold chosenPureAction
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem chosenPureAction_base (w : Col I (PairIndex I) → ZMod N)
    (i : I ⊕ (Fin 2 ⊕ Fin 2)) :
    g • chosenGeneratorBase β w i = chosenGeneratorBase β (chosenPureAction β g r w) i := by
  have hp (v : ZMod N × ZMod N) :
      g • (β.symm v).val = (β.symm (pureColumn N β g v)).val := by
    change _ = (β.symm (β (torsionTranslate N g (β.symm v)))).val
    rw [β.symm_apply_apply]
    rfl
  unfold chosenGeneratorBase orbitPurePoint
  rw [chosenPureAction_split]
  rcases i with i|i|i
  · exact hp _
  · exact hp _
  · exact hp _
#print axioms chosenPureAction_base
end
end Q484.HeightGrid
