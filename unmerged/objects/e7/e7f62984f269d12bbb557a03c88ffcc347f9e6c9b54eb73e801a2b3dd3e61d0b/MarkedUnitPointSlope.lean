import Q484.HeightFull.MarkedCurvePoints
import Q484.HeightFull.MarkedUnitInverse

namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedUnit
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}

def markedY {E : WeierstrassCurve.Affine F} : E.Point → F
  | .zero => 0
  | .some _ y _ => 2*y

noncomputable def markedM {E : WeierstrassCurve.Affine F} : E.Point → E.Point → F
  | .some x y _, .some u t _ => E.slope x u y t
  | _, _ => 0

variable (P Q : (markedShort g₂ g₃).Point)
theorem markedMSq (hp : P ≠ 0) (hq : Q ≠ 0) (hs : P+Q ≠ 0) :
    markedM P Q ^ 2 = markedX P + markedX Q + markedX (P+Q) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u t k =>
      have hn : ¬ (x = u ∧ y = (markedShort g₂ g₃).negY u t) := by
        intro he
        apply hs
        rw [Point.add_of_Y_eq he.1 he.2]
      rw [Point.add_some hn]
      simp only [markedX,markedM,addX,markedShort]
      ring

theorem markedMSecants (hp : P ≠ 0) (hq : Q ≠ 0) (hx : markedX P ≠ markedX Q) :
    markedM P Q = (markedY P - markedY Q)/(2*(markedX P-markedX Q)) ∧
    markedM P (-Q) = (markedY P + markedY Q)/(2*(markedX P-markedX Q)) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u t k =>
      change x ≠ u at hx
      rw [Point.neg_some]
      simp only [markedM,markedY,markedX,slope_of_X_ne hx,markedShort,negY]
      have hd := sub_ne_zero.mpr hx
      constructor <;> field_simp <;> ring

theorem markedMDifference (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : markedX P ≠ markedX Q) (hr : markedY Q ≠ 0) :
    1 / (markedX Q - markedX P) = (markedM P Q - markedM P (-Q)) / markedY Q :=
  slopeDifference _ (markedY P) _ _ _ _ (by norm_num) hx hr
    (markedMSecants P Q hp hq hx).1 (markedMSecants P Q hp hq hx).2

#print axioms markedMSq
#print axioms markedMDifference
end Q484.HeightFull
