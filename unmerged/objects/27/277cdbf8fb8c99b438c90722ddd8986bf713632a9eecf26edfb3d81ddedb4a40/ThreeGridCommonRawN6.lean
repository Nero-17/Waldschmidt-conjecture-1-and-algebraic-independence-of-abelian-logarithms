import Q484.MixedSlots.ThreeGridBox
import Q484.MixedFull.ProductJet
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem threeGridCommonRawN6 (J : ℕ) (M : Matrix (Fin d) (Fin d) ℂ)
    (g S : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (π : Equiv.Perm (JetIndex d J × G))
    (hπ : ∀ i, (π i).1 = i.1 ∧ (π i).2.toAdd = S.val.mulVec i.2.toAdd) :
    signedColumns J (fun x : G => gridPoint (residuePoint ((g*S).val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val)) =
    (signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))).submatrix
        π (Equiv.refl (JetIndex d J × (Fin d → Fin N))) := by
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.refl_apply, signedColumns, Matrix.of_apply,
    (hπ i).1, (hπ i).2, Matrix.mulVec_mulVec, Units.val_mul]

#print axioms threeGridCommonRawN6
end Q484.ChartPhysical
