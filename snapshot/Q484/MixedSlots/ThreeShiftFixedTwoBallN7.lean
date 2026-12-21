import Q484.MixedSlots.ThreeShiftFixedTwoN7
import Q484.MixedSlots.ThreeShiftLongBallN7

namespace Q484.MixedSlots

theorem threeShiftFixedTwoBallN7 {B V : Type} {A : B ⊕ Fin 2 → Type}
    [∀ i, AddCommGroup (A i)] {P : V → B ⊕ Fin 2 → Type}
    [∀ v i, AddCommGroup (P v i)]
    (moving : ∀ i : B, Finset (A (.inl i)))
    (embed : ∀ v i, A i →+ P v i) (base : ∀ v i, P v i)
    (v : V) {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [DecidableEq K]
    (model : (B ⊕ Fin 2) → WeierstrassCurve.Affine K)
    (j : ∀ i, P v i →+ (model i).Point) (y : ∀ i, P v i) (r : ℝ) :
    (∃ l : threeShiftPoleLabelsN7 (threeShiftFixedPolesN7 (A:=A) moving),
      threeShiftLongDiskN7 (model l.1) r (j l.1 (y l.1 -
        threeShiftPoleCenterN7 (threeShiftFixedPolesN7 (A:=A) moving) embed base v l))) ↔
    (∃ i : B, ∃ a ∈ moving i, threeShiftLongDiskN7 (model (.inl i)) r
      (j (.inl i) (y (.inl i) - (embed v (.inl i) a - base v (.inl i))))) ∨
      threeShiftLongDiskN7 (model (.inr 0)) r (j (.inr 0) (y (.inr 0) + base v (.inr 0))) ∨
      threeShiftLongDiskN7 (model (.inr 1)) r (j (.inr 1) (y (.inr 1) + base v (.inr 1))) := by
  simpa only [sub_neg_eq_add] using
    (threeShiftFixedTwoN7 (A:=A) (P:=P) moving embed base v
      (fun i c => threeShiftLongDiskN7 (model i) r (j i (y i - c))))

end Q484.MixedSlots
