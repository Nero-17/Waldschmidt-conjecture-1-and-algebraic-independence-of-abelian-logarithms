import Q484.CrystalFull.JetLabelChord

namespace Q484.CrystalFull
open WeierstrassCurve.Affine Q484.Crystal

theorem jetLabelRecover {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (P T : E.Point) (hp : P ≠ 0) (ht : T ≠ 0)
    (hx : affineCoords E P false ≠ affineCoords E T false) :
    let x := affineCoords E P false
    let y := affineCoords E P true
    let u := affineCoords E T false
    let v := affineCoords E T true
    let a := affineCoords E (P+T) false
    (v-y) * (2*y+E.a₁*x+E.a₃) =
      (u-x)*(u*x+2*x^2+2*E.a₂*x+E.a₄-(u-x)*a-E.a₁*y) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases T with
    | zero => exact (ht rfl).elim
    | some u v g =>
      change x ≠ u at hx
      obtain ⟨a,b,hab,eq,ch,_⟩ := chord_sum_affine h g hx
      rw [eq]
      change (v-y) * (2*y+E.a₁*x+E.a₃) =
        (u-x)*(u*x+2*x^2+2*E.a₂*x+E.a₄-(u-x)*a-E.a₁*y)
      have e₁ := (E.equation_iff x y).mp h.1
      have e₂ := (E.equation_iff u v).mp g.1
      linear_combination e₂ - e₁ + ch

end Q484.CrystalFull
