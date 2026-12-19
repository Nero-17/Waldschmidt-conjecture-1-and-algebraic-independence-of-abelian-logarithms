import Q484.Crystal.TraceChangeRational
import Q484.Crystal.TraceEndRing

namespace Q484.Crystal
open WeierstrassCurve
noncomputable section
variable {L : Type*} [Field L]

def specialN7A : VariableChange L := ⟨1,-1,0,0⟩

def specialN7J (i : L) (hi : i ^ 2 = -1) : VariableChange L :=
  ⟨⟨i, -i, by rw [mul_neg, ← sq, hi, neg_neg], by rw [neg_mul, ← sq, hi, neg_neg]⟩,0,0,0⟩

theorem specialN7A_eq [CharP L 3] (W : WeierstrassCurve L)
    (hW : W = ⟨0,0,0,-1,0⟩) : specialN7A (L := L) • W = W := by
  have h3 : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  rw [hW, WeierstrassCurve.ext_iff, variableChange_def]
  simp [specialN7A, h3] <;> ring

theorem specialN7J_eq (W : WeierstrassCurve L)
    (hW : W = ⟨0,0,0,-1,0⟩) (i : L) (hi : i ^ 2 = -1) :
    specialN7J i hi • W = W := by
  have h4 : (↑((specialN7J i hi).u⁻¹) : L) ^ 4 = 1 := by
    change (-i) ^ 4 = 1
    rw [show 4 = 2 * 2 by rfl, pow_mul, neg_sq, hi]
    ring
  rw [hW, WeierstrassCurve.ext_iff, variableChange_def]
  simp only [h4]
  simp [specialN7J]

variable [DecidableEq L] [IsAlgClosed L] [Infinite L]

private theorem specialN7_some (W : WeierstrassCurve L) [W.IsElliptic]
    (v : VariableChange L) (E : WeierstrassCurve L) [E.IsElliptic] (e : v • W = E)
    (x y : L) (h : W.toAffine.Nonsingular x y) :
    ∃ h', traceChangeTo W v E e (.some x y h) =
      .some (traceChangeX v x) (traceChangeY v x y) h' := by
  subst E
  exact ⟨(trace_change_iff W v x y).mpr h, rfl⟩

theorem specialN7Changes [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic]
    (hW : W = ⟨0,0,0,-1,0⟩) (i : L) (hi : i ^ 2 = -1) :
    ∃ a j : traceEndRing W.toAffine,
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h', a.val (.some x y h) = .some (x+1) y h') ∧
      (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h', j.val (.some x y h) = .some (-x) (i*y) h') := by
  refine ⟨⟨_, trace_change_to_rational W _ W (specialN7A_eq W hW)⟩,
    ⟨_, trace_change_to_rational W _ W (specialN7J_eq W hW i hi)⟩, ?_, ?_⟩
  · intro x y h
    have hx : traceChangeX (specialN7A (L := L)) x = x + 1 := by
      simp [traceChangeX, specialN7A]
    have hy : traceChangeY (specialN7A (L := L)) x y = y := by
      simp [traceChangeY, specialN7A]
    have H := specialN7_some W _ W (specialN7A_eq W hW) x y h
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
    have H := specialN7_some W _ W (specialN7J_eq W hW i hi) x y h
    rw [hx, hy] at H
    exact H

end
end Q484.Crystal
