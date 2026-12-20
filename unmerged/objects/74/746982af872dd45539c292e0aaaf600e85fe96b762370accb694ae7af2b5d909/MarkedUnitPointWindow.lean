import Q484.HeightFull.MarkedUnitPointSlope
import Q484.HeightFull.MarkedUnitSlopeDescent
import Q484.HeightFull.MarkedUnitTripleChoice

namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedUnit
open scoped Classical
variable {F L : Type} [Field F] [CharZero F] [NormedField L] {g₂ g₃ : F}

theorem markedXNeg (P : (markedShort g₂ g₃).Point) : markedX (-P) = markedX P := by
  cases P with
  | zero => rfl
  | some x y h => rw [Point.neg_some]; rfl

theorem markedXDistinct (P Q : (markedShort g₂ g₃).Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hs : P+Q ≠ 0) (hd : P+ -Q ≠ 0) :
    markedX P ≠ markedX Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u t k =>
      intro e
      rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp e with he | he
      · apply hd; rw [he,add_neg_cancel]
      · apply hs; rw [he,neg_add_cancel]

theorem markedMappedMSq (τ : F →+* L) (P Q : (markedShort g₂ g₃).Point)
    (h : validPair {0} P Q) :
    τ (markedM P Q) ^ 2 = τ (markedX P) + τ (markedX Q) + τ (markedX (P+Q)) := by
  simp only [validPair,Finset.mem_singleton] at h
  rw [← map_pow,markedMSq P Q h.1 h.2.1 h.2.2,map_add,map_add]

theorem markedInputSlopes (τ : F →+* L) {P Q u v : (markedShort g₂ g₃).Point}
    {t : Fin 3 → (markedShort g₂ g₃).Point} {R : ℝ}
    (h : pairWindow Q t (fun x => τ (markedX x)) R u v) (hz : P = u ∨ P = v)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hs : P+Q ≠ 0) (hd : P+ -Q ≠ 0) :
    InputSlopes (τ (markedX P)) (τ (markedX Q)) (τ (markedY Q)) R := by
  have hx := markedXDistinct P Q hp hq hs hd
  have hn := markedMSq P (-Q) hp (neg_ne_zero.mpr hq) hd
  rw [markedXNeg] at hn
  exact pairWindow.inputSlopes τ (X := markedX) h hz hp hq hs hd
    (markedY P) (markedY Q) (markedM P Q) (markedM P (-Q))
    ⟨hx,markedMSecants P Q hp hq hx⟩ (markedMSq P Q hp hq hs) hn

#print axioms markedMappedMSq
#print axioms markedInputSlopes
end Q484.HeightFull
