import Q484.HeightFull.ChosenGridExp
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.HeightGrid
noncomputable section
variable {N : ℕ} [NeZero N] (I : Type) [LinearOrder I]

def chosenGridScale (n : ℕ) (hn : n.Coprime N) : CoordinateAut (Col I (PairIndex I)) N :=
  let u := ((ZMod.isUnit_iff_coprime n N).mpr hn).unit
  let f : TorsionCoords I N ≃ₗ[ZMod N] TorsionCoords I N :=
    { toFun := fun x => (u.val : ZMod N) • x
      invFun := fun x => (u⁻¹.val : ZMod N) • x
      left_inv := fun x => by dsimp only; rw [smul_smul,Units.inv_mul,one_smul]
      right_inv := fun x => by dsimp only; rw [smul_smul,Units.mul_inv,one_smul]
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun a x => smul_comm _ _ _ }
  (columnSplit I N).trans ((((LinearEquiv.refl (ZMod N) (ZMod N)).prodCongr f).prodCongr
    (LinearEquiv.refl (ZMod N) (PureCopies (ZMod N)))).trans (columnSplit I N).symm)

theorem chosenGridScale_split (n : ℕ) (hn : n.Coprime N) (w : Col I (PairIndex I) → ZMod N) :
    columnSplit I N (chosenGridScale I n hn w) =
      ((w .scalar,fun i => (-(n:ZMod N)*w (.log i 0),-(n:ZMod N)*w (.log i 1)),
        fun j => -(n:ZMod N)*w (.center j)),(columnSplit I N w).2) := by
  unfold chosenGridScale
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · funext i
    exact Prod.ext ((mul_neg (n:ZMod N) _).trans (neg_mul _ _).symm)
      ((mul_neg (n:ZMod N) _).trans (neg_mul _ _).symm)
  · funext j
    exact (mul_neg (n:ZMod N) _).trans (neg_mul _ _).symm

#print axioms chosenGridScale_split
end
end Q484.Height

