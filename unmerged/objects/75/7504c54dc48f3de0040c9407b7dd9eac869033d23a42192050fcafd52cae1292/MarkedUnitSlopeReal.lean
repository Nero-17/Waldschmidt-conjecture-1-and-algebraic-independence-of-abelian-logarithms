import Q484.HeightFull.MarkedUnitPointSlope
import Q484.HeightFull.SigmaChordFormula

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}
set_option maxHeartbeats 1000000

theorem markedMTangent (Q : (markedShort g₂ g₃).Point) (hq : Q ≠ 0) (hs : Q+Q ≠ 0) :
    markedM Q Q = (6 * markedX Q^2 - g₂/2)/(2*markedY Q) := by
  cases Q with
  | zero => exact (hq rfl).elim
  | some x y k =>
    have hn : y ≠ (markedShort g₂ g₃).negY x y := by
      intro he
      exact hs (Point.add_of_Y_eq rfl he)
    change (markedShort g₂ g₃).slope x x y y = (6*x^2-g₂/2)/(2*(2*y))
    rw [slope_of_Y_ne rfl hn]
    simp only [markedShort,negY]
    have hy : y ≠ 0 := by intro ey; apply hn; simp [markedShort,negY,ey]
    simp only [zero_mul,add_zero,zero_add,mul_zero,sub_zero,sub_neg_eq_add,← two_mul]
    field_simp
    <;> ring

theorem markedSlopeReal (σ : F →+* ℂ) {S A X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S A X Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (P Q : (markedShort g₂ g₃).Point) (hp : P ≠ 0) (hq : Q ≠ 0) (hs : P+Q ≠ 0)
    (u v : ℂ) (su : S u ≠ 0) (sv : S v ≠ 0) (suv : S (u+v) ≠ 0)
    (ax : σ (markedX P) = X u) (ay : σ (markedY P) = Y u)
    (bx : σ (markedX Q) = X v) (byy : σ (markedY Q) = Y v)
    (ode : deriv Y v = 6 * X v ^ 2 - σ g₂ / 2) :
    σ (markedM P Q) = ζ (u+v)-ζ u-ζ v := by
  rw [← coverSlope_eq d simple u v su sv suv]
  unfold coverSlope
  split
  · rename_i he
    have e : markedX P = markedX Q := σ.injective (ax.trans (he.trans bx.symm))
    have same : P = Q := by
      cases P with
      | zero => exact (hp rfl).elim
      | some x y h =>
        cases Q with
        | zero => exact (hq rfl).elim
        | some a b k =>
          rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp e with eq | eq
          · exact eq
          · exact (hs (by rw [eq,neg_add_cancel])).elim
    subst P
    rw [markedMTangent Q hq hs,map_div₀,map_sub,map_mul,map_pow,map_div₀,map_mul,
      map_ofNat,map_ofNat,bx,byy,ode]
  · rename_i he
    have hx : markedX P ≠ markedX Q := fun eq => he (ax.symm.trans ((congrArg σ eq).trans bx))
    rw [(markedMSecants P Q hp hq hx).1,map_div₀,map_sub,map_mul,map_sub,map_ofNat,ax,ay,bx,byy]

#print axioms markedSlopeReal
end Q484.HeightFull


