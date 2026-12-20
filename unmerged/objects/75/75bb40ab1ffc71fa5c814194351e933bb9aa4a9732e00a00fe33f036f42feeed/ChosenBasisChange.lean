import Q484.HeightFull.ChosenGeneratorSigmaGrid
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {I B : Type} [LinearOrder I] [AddCommGroup B]
    {N : ℕ} [NeZero N] (β β' : killedBy N B ≃+ ZMod N × ZMod N)
    (r : ZMod N ≃+ ZMod N)
local notation "M" => Matrix (Fin 2) (Fin 2) (ZMod N)

def chosenBasisBlock (a : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N)) (X : M) : M :=
  Matrix.of fun i j => if i = 0 then (a (X 0 j,X 1 j)).1 else (a (X 0 j,X 1 j)).2

theorem chosenBasisBlock_inv (a : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N)) (X : M) :
    chosenBasisBlock a.symm (chosenBasisBlock a X) = X := by
  ext i j
  fin_cases i <;> simp [chosenBasisBlock]

def chosenBasisPair (a : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N)) : M ≃+ M where
  toFun := chosenBasisBlock a
  invFun := chosenBasisBlock a.symm
  left_inv := chosenBasisBlock_inv a
  right_inv := chosenBasisBlock_inv a.symm
  map_add' X Y := by
    ext i j
    simp only [chosenBasisBlock,Matrix.of_apply,Matrix.add_apply]
    rw [show (X 0 j + Y 0 j, X 1 j + Y 1 j) = (X 0 j, X 1 j) + (Y 0 j,Y 1 j) from rfl,map_add]
    split <;> rfl

def chosenBasisChange : CoordinateAut (Col I (PairIndex I)) N :=
  let a := β.symm.trans β'
  let f := (AddEquiv.piCongrRight (fun _ : I => a)).prodCongr
    (AddEquiv.piCongrRight (fun _ : PairIndex I => r))
  let b := (chosenBasisPair a).prodCongr (chosenBasisPair a)
  let c := LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap N) f.bijective
  let d := LinearEquiv.ofBijective (b.toAddMonoidHom.toZModLinearMap N) b.bijective
  (columnSplit I N).trans ((((LinearEquiv.refl (ZMod N) (ZMod N)).prodCongr c).prodCongr
    d).trans (columnSplit I N).symm)

theorem chosenBasisChange_split (w : Col I (PairIndex I) → ZMod N) :
    let t := columnSplit I N w
    let a := β.symm.trans β'
    columnSplit I N (chosenBasisChange β β' r w) =
      ((t.1.1,fun i => a (t.1.2.1 i),fun j => r (t.1.2.2 j)),
       chosenBasisBlock a t.2.1,chosenBasisBlock a t.2.2) := by
  unfold chosenBasisChange
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem chosenBasisChange_base (w : Col I (PairIndex I) → ZMod N)
    (i : I ⊕ (Fin 2 ⊕ Fin 2)) :
    chosenGeneratorBase β' (chosenBasisChange β β' r w) i = chosenGeneratorBase β w i := by
  have hp (v : ZMod N × ZMod N) :
      (β'.symm ((β.symm.trans β') v)).val = (β.symm v).val := by
    rw [AddEquiv.trans_apply,β'.symm_apply_apply]
  unfold chosenGeneratorBase orbitPurePoint
  rw [chosenBasisChange_split]
  rcases i with i|i|i <;> exact hp _
#print axioms chosenBasisChange_base
end
end Q484.HeightGrid
