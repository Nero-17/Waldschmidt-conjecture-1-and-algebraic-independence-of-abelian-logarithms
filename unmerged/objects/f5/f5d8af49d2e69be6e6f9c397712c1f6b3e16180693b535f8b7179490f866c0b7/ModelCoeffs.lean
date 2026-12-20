import Q484.Signed.CMFibreActualImage

namespace Q484.JointCrystal
open Q484.Crystal

theorem cm_coeffs_mem {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (F : Subfield K) (ha : E.a₂ ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (P Q : E.toAffine.Point)
    (hp : ∀ b, affineCoords E.toAffine P b ∈ F)
    (hq : ∀ b, affineCoords E.toAffine Q b ∈ F)
    (np : P ≠ 0) (nq : Q ≠ 0)
    (hne : affineCoords E.toAffine P false ≠ affineCoords E.toAffine Q false) :
    E.a₄ ∈ F ∧ E.a₆ ∈ F := by
  have line (x y : K) (h : E.toAffine.Nonsingular x y) (hx : x ∈ F) (hy : y ∈ F) :
      E.a₄ * x + E.a₆ ∈ F := by
    have e := (E.toAffine.equation_iff x y).mp h.1
    change y ^ 2 + E.a₁ * x * y + E.a₃ * y =
      x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ at e
    rw [h1, h3] at e
    have r : E.a₄ * x + E.a₆ = y ^ 2 - (x ^ 3 + E.a₂ * x ^ 2) := by
      linear_combination -e
    rw [r]
    exact F.sub_mem (F.pow_mem hy _) (F.add_mem (F.pow_mem hx _) (F.mul_mem ha (F.pow_mem hx _)))
  cases P with
  | zero => exact (np rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (nq rfl).elim
    | some u v k =>
      have hx : x ∈ F := hp false
      have hu : u ∈ F := hq false
      have e := line x y h hx (hp true)
      have f := line u v k hu (hq true)
      have a : E.a₄ ∈ F := by
        have r : E.a₄ = (E.a₄ * x + E.a₆ - (E.a₄ * u + E.a₆)) / (x - u) := by
          apply (eq_div_iff (sub_ne_zero.mpr (show x ≠ u from hne))).mpr
          ring
        rw [r]
        exact F.div_mem (F.sub_mem e f) (F.sub_mem hx hu)
      refine ⟨a, ?_⟩
      simpa only [add_sub_cancel_left] using F.sub_mem e (F.mul_mem a hx)

end Q484.JointCrystal
