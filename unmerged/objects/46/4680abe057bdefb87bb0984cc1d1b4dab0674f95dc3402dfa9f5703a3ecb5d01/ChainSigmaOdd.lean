import Q484.Crystal.TracePeriodPrimitive

namespace Q484.JointCrystal
open Q484.Crystal

theorem chainSigmaOdd (p : PeriodPair) (z : ℂ) :
    tracePeriodZeta p (-z) = -tracePeriodZeta p z := by
  have he (w : p.lattice) :
      traceNegativeZetaTerm ((-w : p.lattice) : ℂ) (-z) =
      -traceNegativeZetaTerm (w : ℂ) z := by
    change traceNegativeZetaTerm (-(w : ℂ)) (-z) = _
    unfold traceNegativeZetaTerm
    rw [show -z - -(w : ℂ) = -(z - (w : ℂ)) by ring, inv_neg, inv_neg, neg_sq]
    ring
  unfold tracePeriodZeta
  rw [← (Equiv.neg p.lattice).tsum_eq (fun w => traceNegativeZetaTerm w.val (-z))]
  change -(∑' w : p.lattice, traceNegativeZetaTerm ((-w : p.lattice) : ℂ) (-z)) = _
  simp only [he, tsum_neg]

#print axioms chainSigmaOdd
end Q484.JointCrystal
