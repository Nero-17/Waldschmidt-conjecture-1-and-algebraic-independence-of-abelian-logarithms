import Q484.Crystal.RealVeluGroundTower23
import Q484.Crystal.ExceptionLiftQuotient
import Q484.MixedSlots.ThreeShiftFixed

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine

theorem firstDeuringRealVeluGroundCount23 (F : Type) [Field F]
    {L I : Type} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [Finite I]
    [CharZero L] [IsAlgClosed L] [DecidableEq L]
    (E : I → WeierstrassCurve.Affine F) [∀ i, (E i).IsElliptic]
    (count : TraceTorsionCount.{0} (ringChar L)) :
    ∃ D : IntermediateField F L, FiniteDimensional F D ∧
      (∀ i, ((E i).baseChange D).baseChange L = (E i).baseChange L) ∧
      ∀ i (P : Point (((E i).baseChange D).baseChange L)), (4900 : ℕ) • P = 0 →
        ∀ b, ∃ a : D, algebraMap D L a = affineCoords _ P b := by
  letI : CharP L (ringChar L) := ringChar.charP L
  letI : ∀ i, Finite {P : Point ((E i).baseChange L) // (4900 : ℕ) • P = 0} := by
    intro i
    letI : WeierstrassCurve.IsElliptic ((E i).baseChange L) := by
      change WeierstrassCurve.IsElliptic (WeierstrassCurve.map (E i) (algebraMap F L))
      infer_instance
    have card : Nat.card (killedBy 4900 (Point ((E i).baseChange L))) = 4900 ^ 2 := by
      apply count L ((E i).baseChange L) 4900 (by decide)
      exact mt (CharP.cast_eq_zero_iff L (ringChar L) 4900).mpr
        (Nat.cast_ne_zero.mpr (by decide))
    exact Nat.finite_of_card_ne_zero (card.trans_ne (by decide))
  exact firstDeuringRealVeluGroundTower23 F (L := L) E

#print axioms firstDeuringRealVeluGroundCount23
end Q484.Crystal.NeroFirstCopy
