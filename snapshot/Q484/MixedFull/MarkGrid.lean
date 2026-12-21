import Q484.Mixed.MarkPermutation
import Q484.Readout.ShiftResidue

namespace Q484.Mixed
open Q484.Readout
noncomputable section

variable {n N : ℕ} [NeZero N] (b : Fin n → ZMod N)

private theorem markGrid_formula (x : FullGrid (Fin n) N) :
    markPermutation (Equiv.refl (FullGrid (Fin n) N)) Fin.val b x =
      (x.1, x.2.1 + x.1.val • b, x.2.2) :=
  markPermutation_apply (Equiv.refl (FullGrid (Fin n) N)) Fin.val b x

def markGrid : FullGrid (Fin n) N ≃+ FullGrid (Fin n) N where
  toEquiv := markPermutation (Equiv.refl (FullGrid (Fin n) N)) Fin.val b
  map_add' := by
    intro x y
    change markPermutation (Equiv.refl (FullGrid (Fin n) N)) Fin.val b (x+y) =
      markPermutation (Equiv.refl (FullGrid (Fin n) N)) Fin.val b x +
        markPermutation (Equiv.refl (FullGrid (Fin n) N)) Fin.val b y
    simp only [markGrid_formula, Prod.fst_add, Prod.snd_add]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hs : (x.1 + y.1).val • b = x.1.val • b + y.1.val • b := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Fin.val_add,
        ZMod.natCast_mod, Nat.cast_add, add_mul]
    change x.2.1 + y.2.1 + (x.1 + y.1).val • b =
      (x.2.1 + x.1.val • b) + (y.2.1 + y.1.val • b)
    rw [hs, add_add_add_comm]

theorem markGrid_toEquiv : (markGrid b).toEquiv =
    markPermutation (Equiv.refl (FullGrid (Fin n) N)) Fin.val b := rfl

theorem markGrid_apply (x : FullGrid (Fin n) N) :
    markGrid b x = (x.1, x.2.1 + x.1.val • b, x.2.2) :=
  markGrid_formula b x

end
end Q484.Mixed
