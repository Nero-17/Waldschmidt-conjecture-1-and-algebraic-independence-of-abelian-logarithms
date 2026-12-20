import Q484.HeightComplex.RankShortEquiv
import Q484.Height.BernardiCoordinates
import Q484.Signed.CMPointFree
import Q484.HeightFull.MarkedUnitPointSlope

namespace Q484.Height
open Q484.Signed Q484.HeightFull WeierstrassCurve.Affine
variable {I : Type} (W : WeierstrassCurve.Affine ℤ)
  (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
  (m : ℕ) (hm : 0 < m) (i : I)
include free hm
theorem rankShortDenom :
    2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃ ≠ 0 := by
  have hn := cm_point_free free i (2*m) (by omega)
  rw [mul_smul,two_smul] at hn
  cases e : m • P i with
  | zero => exact (cm_point_free free i m hm e).elim
  | some x y h =>
    rw [e] at hn
    intro hz
    apply hn
    apply Point.add_of_Y_eq rfl
    change 2*y + (W.a₁ : ℚ)*x + W.a₃ = 0 at hz
    simp only [negY,WeierstrassCurve.map,Int.coe_castRingHom]
    linear_combination hz

#print axioms rankShortDenom


theorem rankShortFrameAt {D : WeierstrassCurve.Affine ℚ}
    (Q : D.Point)
    (hx : markedX Q = bernardiX (m • P i) + (W.b₂ : ℚ)/12)
    (hy : markedY Q = 2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) :
    markedY Q ≠ 0 ∧ bernardiY Q ≠ 0 ∧
    (-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
      (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃)) =
      -2 * markedX Q / markedY Q ∧
    -2 * markedX Q / markedY Q = -bernardiX Q / bernardiY Q := by
  have hn : markedY Q ≠ 0 := hy.symm ▸ rankShortDenom W P free m hm i
  have hyy : markedY Q = 2 * bernardiY Q := by cases Q <;> simp [markedY,bernardiY]
  have hxx : markedX Q = bernardiX Q := by cases Q <;> rfl
  have hny : bernardiY Q ≠ 0 := fun h => hn (by rw [hyy,h,mul_zero])
  refine ⟨hn,hny,by rw [hx,hy],?_⟩
  rw [hxx,hyy]
  field_simp

#print axioms rankShortFrameAt


theorem rankShortFrameCast (K : Type) [Field K] [CharZero K]
    {D : WeierstrassCurve.Affine ℚ} (Q : D.Point)
    (hx : markedX Q = bernardiX (m • P i) + (W.b₂ : ℚ)/12)
    (hy : markedY Q = 2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) :
    ((markedY Q : ℚ) : K) ≠ 0 ∧ (bernardiY Q : K) ≠ 0 ∧
    ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
      (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : K) =
      -2 * ((markedX Q : ℚ) : K) / ((markedY Q : ℚ) : K) ∧
    -2 * ((markedX Q : ℚ) : K) / ((markedY Q : ℚ) : K) = -(bernardiX Q : K) / (bernardiY Q : K) := by
  obtain ⟨hn,hny,he,h⟩ := rankShortFrameAt W P free m hm i Q hx hy
  refine ⟨by exact_mod_cast hn,by exact_mod_cast hny,?_,?_⟩
  · rw [he]
    push_cast <;> rfl
  · simpa using congrArg (fun x : ℚ => (x : K)) h

#print axioms rankShortFrameCast



theorem rankShortFrame (hW : W.Δ ≠ 0) (K : Type) [Field K] [CharZero K] :
    let Q := rankShortEquiv W hW (m • P i)
    ((markedY Q : ℚ) : K) ≠ 0 ∧ (bernardiY Q : K) ≠ 0 ∧
    ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
      (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : K) =
      -2 * ((markedX Q : ℚ) : K) / ((markedY Q : ℚ) : K) ∧
    -2 * ((markedX Q : ℚ) : K) / ((markedY Q : ℚ) : K) = -(bernardiX Q : K) / (bernardiY Q : K) := by
  have ha := cm_point_free free i m hm
  exact rankShortFrameCast W P free m hm i K _ (rankShortX W hW _ ha) (rankShortY W hW _ ha)

#print axioms rankShortFrame
end Q484.Height
