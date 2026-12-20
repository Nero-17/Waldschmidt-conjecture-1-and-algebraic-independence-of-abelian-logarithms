import Q484.Crystal.ExceptionNeroSpecialN7Relations

namespace Q484.Crystal
open WeierstrassCurve
noncomputable section
set_option maxHeartbeats 1200000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]

private theorem specialN7CanonicalSome (W : WeierstrassCurve L) [W.IsElliptic]
    (v : VariableChange L) (E : WeierstrassCurve L) [E.IsElliptic] (e : v • W = E)
    (x y : L) (h : W.toAffine.Nonsingular x y) :
    ∃ h', traceChangeTo W v E e (.some x y h) =
      .some (traceChangeX v x) (traceChangeY v x y) h' := by
  subst E
  exact ⟨(trace_change_iff W v x y).mpr h, rfl⟩


variable [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic]
    (hW : W = ⟨0,0,0,-1,0⟩) (i : L) (hi : i ^ 2 = -1)

def specialN7ZetaEnd : traceEndRing W.toAffine :=
  ⟨_, trace_change_to_rational W _ W (specialN7A_eq W hW)⟩

def specialN7JEnd : traceEndRing W.toAffine :=
  ⟨_, trace_change_to_rational W _ W (specialN7J_eq W hW i hi)⟩

theorem specialN7EndCoords :
    let a := specialN7ZetaEnd W hW
    let j := specialN7JEnd W hW i hi;
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h', a.val (.some x y h) = .some (x+1) y h') ∧
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h', j.val (.some x y h) = .some (-x) (i*y) h') := by
  constructor
  · intro x y h
    have hx : traceChangeX (specialN7A (L := L)) x = x + 1 := by
      simp [traceChangeX, specialN7A]
    have hy : traceChangeY (specialN7A (L := L)) x y = y := by
      simp [traceChangeY, specialN7A]
    have H := specialN7CanonicalSome W _ W (specialN7A_eq W hW) x y h
    rw [hx, hy] at H
    exact H
  · intro x y h
    have hx : traceChangeX (specialN7J i hi) x = -x := by
      change (-i)^2 * (x - 0) = -x
      rw [neg_sq, hi]
      ring
    have hy : traceChangeY (specialN7J i hi) x y = i*y := by
      change (-i)^3 * (y - 0 * (x - 0) - 0) = i*y
      rw [pow_succ, neg_sq, hi]
      ring
    have H := specialN7CanonicalSome W _ W (specialN7J_eq W hW i hi) x y h
    rw [hx, hy] at H
    exact H


theorem specialN7Unique (a j : traceEndRing W.toAffine)
    (ha : ∀ x y (h : W.toAffine.Nonsingular x y), ∃ h', a.val (.some x y h) = .some (x+1) y h')
    (hj : ∀ x y (h : W.toAffine.Nonsingular x y), ∃ h', j.val (.some x y h) = .some (-x) (i*y) h') :
    a = specialN7ZetaEnd W hW ∧ j = specialN7JEnd W hW i hi := by
  obtain ⟨ha',hj'⟩ := specialN7EndCoords W hW i hi
  constructor
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro P
    cases P with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | some x y h =>
      obtain ⟨_,e⟩ := ha x y h
      obtain ⟨_,e'⟩ := ha' x y h
      exact e.trans e'.symm
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro P
    cases P with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | some x y h =>
      obtain ⟨_,e⟩ := hj x y h
      obtain ⟨_,e'⟩ := hj' x y h
      exact e.trans e'.symm

theorem specialN7Canonical :
    let a := specialN7ZetaEnd W hW
    let j := specialN7JEnd W hW i hi;
      (∀ x, a.val (a.val x) + a.val x + x = 0) ∧
      (∀ x, j.val (a.val x) = a.val (a.val (j.val x))) ∧
      (∀ x, j.val (j.val x) = -x) ∧
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h',
        a.val (.some x y h) = .some (x+1) y h') ∧
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h',
        j.val (.some x y h) = .some (-x) (i*y) h') := by
  obtain ⟨a,j,hc,ht,hs,ha,hj⟩ := specialN7Relations W hW i hi
  obtain ⟨rfl,rfl⟩ := specialN7Unique W hW i hi a j ha hj
  exact ⟨hc,ht,hs,ha,hj⟩

#print axioms specialN7Canonical
end
end Q484.Crystal
