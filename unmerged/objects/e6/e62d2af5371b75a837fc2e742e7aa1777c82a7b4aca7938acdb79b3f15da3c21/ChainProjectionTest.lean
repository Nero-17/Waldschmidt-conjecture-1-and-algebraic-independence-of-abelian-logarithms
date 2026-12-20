import Q484.SingleCrystal.ChainPullLoci
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Division Finset
open scoped Classical Fin.CommRing
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] {N d : ℕ} [NeZero N]
    (h : Fin d ≃ Col I J) (a : I)

def curveProjectionLift (y : Option (Fin 2) → Fin 2 → ZMod N) :
    CurveBoxBlock I → Fin 2 → ZMod N
  | .inl i => if i = a then -y none else 0
  | .inr (.inl j) => y (some j)
  | .inr (.inr _) => 0

theorem curveProjection_sum (f : (Option (Fin 2) → Fin 2 → ZMod N) → ℕ) :
    (∑ v, f (curveProjection a v)) * Fintype.card (Option (Fin 2) → Fin 2 → ZMod N) =
      Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N) * ∑ y, f y := by
  have eq (v : CurveBoxBlock I → Fin 2 → ZMod N) (y : Option (Fin 2) → Fin 2 → ZMod N) :
      curveProjection a (v + curveProjectionLift a y) = curveProjection a v + y := by
    funext j
    cases j <;> simp [curveProjection,curveProjectionLift,neg_add,add_comm]
  have left (y : Option (Fin 2) → Fin 2 → ZMod N) :
      (∑ v, f (curveProjection a v + y)) = ∑ v, f (curveProjection a v) := by
    simp_rw [← eq]
    exact Equiv.sum_comp (Equiv.addRight (curveProjectionLift a y)) (f ∘ curveProjection a)
  have right (v : CurveBoxBlock I → Fin 2 → ZMod N) :
      (∑ y, f (curveProjection a v + y)) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.addLeft (curveProjection a v)) f
  have all := Finset.sum_comm (s := univ) (t := univ) (f := fun v y => f (curveProjection a v + y))
  simp only [left,right,sum_const,card_univ,smul_eq_mul] at all
  rw [mul_comm]
  exact all.symm

theorem curveProjection_test (test : FullGrid (Fin 2) N → Prop) (q : ℕ)
    (hb : ∀ x, (univ.filter fun y => ¬test (x + gridTorsionEmbed (Fin 2) N y)).card * q ≤
      Fintype.card (Option (Fin 2) → Fin 2 → ZMod N)) (x : Fin d → ZMod N) :
    (univ.filter fun v => ¬test (curveMarkedSource h a (x + curveSampleEmbed h v))).card * q ≤
      Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N) := by
  simp_rw [curveProjection_add]
  specialize hb (curveMarkedSource h a x)
  rw [card_filter] at hb ⊢
  let f := fun y => if ¬test (curveMarkedSource h a x + gridTorsionEmbed (Fin 2) N y) then (1:ℕ) else 0
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Option (Fin 2) → Fin 2 → ZMod N))
  rw [mul_right_comm]
  change (∑ v, f (curveProjection a v)) * _ * q ≤ _
  rw [curveProjection_sum, mul_assoc]
  exact Nat.mul_le_mul_left _ hb

end
end Q484.JointCrystal

