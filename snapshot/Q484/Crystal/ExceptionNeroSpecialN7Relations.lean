import Q484.Crystal.ExceptionNeroSpecialN7Change
import Q484.Crystal.ExceptionNeroSpecialN7Chord
import Q484.Crystal.ExceptionNeroSpecialN7Twist

namespace Q484.Crystal
open WeierstrassCurve
set_option maxHeartbeats 1200000

theorem specialN7Relations {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic]
    (hW : W = ⟨0,0,0,-1,0⟩) (i : L) (hi : i^2 = -1) :
    ∃ a j : traceEndRing W.toAffine,
      (∀ x, a.val (a.val x) + a.val x + x = 0) ∧
      (∀ x, j.val (a.val x) = a.val (a.val (j.val x))) ∧
      (∀ x, j.val (j.val x) = -x) ∧
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h',
        a.val (.some x y h) = .some (x+1) y h') ∧
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h',
        j.val (.some x y h) = .some (-x) (i*y) h') := by
  have h₁ : W.a₁ = 0 := by rw [hW]
  have h₂ : W.a₂ = 0 := by rw [hW]
  have h₃ : W.a₃ = 0 := by rw [hW]
  obtain ⟨a,j,ha,hj⟩ := specialN7Changes W hW i hi
  obtain ⟨ht,hj2⟩ := NeroFirstCopy.specialN7Twist W h₁ h₃ i hi a j ha hj
  refine ⟨a,j,?_,ht,hj2,ha,hj⟩
  intro P
  cases P with
  | zero =>
    change a.val (a.val 0) + a.val 0 + 0 = 0
    simp only [map_zero, add_zero]
  | some x y h =>
    obtain ⟨hQ,eQ⟩ := ha x y h
    obtain ⟨hR,eR⟩ := ha _ _ hQ
    rw [eQ,eR]
    exact exceptionNeroSpecialN7Chord W h₁ h₂ h₃ h hQ hR

#print axioms specialN7Relations
end Q484.Crystal
