import Mathlib

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1200000

variable {L : Type} [Field L] [IsAlgClosed L] [CharP L 3]

theorem specialN7Root (W : WeierstrassCurve L) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₂ : W.a₂ ≠ 0) :
    ∃ x y : L, W.toAffine.Nonsingular x y ∧ y ≠ 0 ∧
      W.a₂ * y^2 = (W.a₂*x - W.a₄)^2 := by
  have hc : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq
    ((W.a₄^2 - W.a₂*W.a₆) / W.a₂) (by decide : 0 < (3 : ℕ))
  have hx' := (eq_div_iff h₂).mp hx
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) (by decide : 0 < (2 : ℕ))
  have he : W.toAffine.Nonsingular x y := by
    rw [← equation_iff_nonsingular, equation_iff']
    simp only [toAffine, h₁,h₃,hy]
    ring
  have ht : W.a₂ * y^2 = (W.a₂*x - W.a₄)^2 := by
    linear_combination W.a₂ * hy + hx' + W.a₂*W.a₄*x*hc
  refine ⟨x,y,he,?_,ht⟩
  intro h
  have hx0 : W.a₂*x - W.a₄ = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← ht,h]
    ring
  have hn := ((nonsingular_iff' ..).mp he).2
  rcases hn with hn | hn
  · apply hn
    simp only [toAffine, h₁, zero_mul]
    linear_combination hx0 - (x^2 + W.a₂*x)*hc
  · apply hn
    simp [toAffine, h₁, h₃, h]

theorem specialN7CompleteSquare (W : WeierstrassCurve L) :
    ∃ v : VariableChange L, (v • W).a₁ = 0 ∧ (v • W).a₃ = 0 := by
  have hc : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  refine ⟨⟨1,0,W.a₁,W.a₃⟩, ?_, ?_⟩
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination W.a₁ * hc
  · simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination W.a₃ * hc

#print axioms specialN7Root
end Q484.Crystal
