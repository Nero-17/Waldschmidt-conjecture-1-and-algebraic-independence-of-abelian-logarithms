import Q484.HeightFull.LongTorsionPoint

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 2500000

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)

def threeShiftLongDiskN7 (r : ℝ) (P : W.Point) : Prop :=
  P = 0 ∨ affineCoords W P true ≠ 0 ∧
    ‖1 / affineCoords W P true‖ ≤ r^3 ∧
    ‖affineCoords W P false / affineCoords W P true‖ ≤ r

include h₁ h₃ in
theorem threeShiftLongNegN7 {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (P : W.Point) (h : threeShiftLongDiskN7 W r P) :
    threeShiftLongDiskN7 W r (-P) := by
  rcases h with h | ⟨hy, hw, hz⟩
  · subst P
    exact Or.inl neg_zero
  cases P with
  | zero => exact Or.inl neg_zero
  | some x y he =>
    obtain ⟨hne, hw', ha⟩ := longBallNeg W h₁ h₃ hr hr1 x y hy hz hw
    rw [Point.neg_some]
    refine Or.inr ⟨hne,hw',?_⟩
    change ‖x / W.negY x y‖ ≤ r
    have h2 : r^2 ≤ r := pow_le_of_le_one hr hr1.le (by decide)
    have hb := IsUltrametricDist.norm_add_le_max (x / W.negY x y + x/y) (-(x/y))
    rw [add_neg_cancel_right, norm_neg] at hb
    exact hb.trans (max_le (ha.trans h2) hz)

include h₁ h₂ h₃ h₄ h₆ in
theorem threeShiftLongAddN7 {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (P Q : W.Point) (hp : threeShiftLongDiskN7 W r P) (hq : threeShiftLongDiskN7 W r Q) :
    threeShiftLongDiskN7 W r (P + Q) := by
  by_cases ep : P = 0
  · simpa only [ep, zero_add] using hq
  by_cases eq : Q = 0
  · simpa only [eq, add_zero] using hp
  obtain ⟨hy, hw, hz⟩ := Or.resolve_left hp ep
  obtain ⟨hv, hv', hu⟩ := Or.resolve_left hq eq
  obtain ⟨mem, ha⟩ := longBallPointStep W h₁ h₂ h₃ h₄ h₆ hr hr1 P Q ep eq hy hv hz hw hu hv'
  rcases mem with hzero | ⟨hn, hb⟩
  · exact Or.inl hzero
  refine Or.inr ⟨hn,hb,?_⟩
  let z := fun R => affineCoords W R false / affineCoords W R true
  have h2 : r^2 ≤ r := pow_le_of_le_one hr hr1.le (by decide)
  have hsum := (IsUltrametricDist.norm_add_le_max (z P) (z Q)).trans (max_le hz hu)
  have ht := (IsUltrametricDist.norm_add_le_max
    (z (P+Q) - z P - z Q) (z P + z Q)).trans (max_le (ha.trans h2) hsum)
  rw [sub_sub, sub_add_cancel] at ht
  exact ht

include h₁ h₂ h₃ h₄ h₆ in
theorem threeShiftLongBallN7 {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ B : AddSubgroup W.Point, ∀ P, P ∈ B ↔
      P = 0 ∨ affineCoords W P true ≠ 0 ∧ ‖1 / affineCoords W P true‖ ≤ r^3 ∧
        ‖-affineCoords W P false / affineCoords W P true‖ ≤ r := by
  let B : AddSubgroup W.Point :=
    { carrier := {P | threeShiftLongDiskN7 W r P}
      zero_mem' := Or.inl rfl
      neg_mem' := fun {P} h => threeShiftLongNegN7 W h₁ h₃ hr hr1 P h
      add_mem' := fun {P Q} h k => threeShiftLongAddN7 W h₁ h₂ h₃ h₄ h₆ hr hr1 P Q h k }
  refine ⟨B, fun P => ?_⟩
  rw [neg_div, norm_neg]
  exact Iff.rfl

#print axioms threeShiftLongBallN7
end Q484.MixedSlots
