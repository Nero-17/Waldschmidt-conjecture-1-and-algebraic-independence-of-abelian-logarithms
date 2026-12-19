import Q484.Crystal.ExceptionNeroSpecialN7Canonical
import Q484.Crystal.ExceptionNeroFirstSameArrows
import Q484.Crystal.ExceptionSpecialOriginN6

namespace Q484.Crystal.NeroFirstCopy

theorem actualQuat {L D₀ : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3] [Ring D₀]
    (W : WeierstrassCurve L) [W.IsElliptic] (hW : W = ⟨0,0,0,-1,0⟩)
    (i : L) (hi : i ^ 2 = -1) (inclD : traceEndRing W.toAffine →+* D₀) :
    let w := 2 * inclD (specialN7ZetaEnd W hW) + 1
    let j := inclD (specialN7JEnd W hW i hi)
    w ^ 2 = -3 ∧ j ^ 2 = -1 ∧ j * w = -(w * j) := by
  obtain ⟨cycl, twist, jj, _⟩ := specialN7Canonical W hW i hi
  obtain ⟨hz, ht, hs⟩ := firstSameArrows inclD (specialN7ZetaEnd W hW)
    (specialN7JEnd W hW i hi) cycl twist jj
  obtain ⟨hw, ha, hj⟩ := exceptionSpecialOriginN6 _ _ hz ht hs
  exact ⟨hw, hj, ha.trans (neg_mul _ _)⟩

#print axioms actualQuat

end Q484.Crystal.NeroFirstCopy
