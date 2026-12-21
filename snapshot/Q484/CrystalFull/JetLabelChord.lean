import Q484.Crystal.TraceChangeResidue
import Q484.Crystal.Chord

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine

theorem jetLabelChord {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (P T : E.Point) (hp : P ≠ 0) (ht : T ≠ 0)
    (hx : affineCoords E P false ≠ affineCoords E T false) :
    (affineCoords E T true - affineCoords E P true) *
        (affineCoords E P false - affineCoords E (P+T) false) =
      (affineCoords E T false - affineCoords E P false) *
        (affineCoords E P true + affineCoords E (P+T) true +
          E.a₁ * affineCoords E (P+T) false + E.a₃) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases T with
    | zero => exact (ht rfl).elim
    | some u v g =>
      change x ≠ u at hx
      obtain ⟨a,b,hab,eq,_,ch⟩ := chord_sum_affine h g hx
      rw [eq]
      change (v-y)*(x-a) = (u-x)*(y+b+E.a₁*a+E.a₃)
      linear_combination ch

end Q484.CrystalFull
