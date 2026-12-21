import Q484.MixedSlots.ThreeShiftJointBoxN6
import Q484.MovingCompare.RowSplit

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
variable {d N J : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "I" => JetIndex d J × G
local notation "Y" => JetIndex d J × (Fin d → Fin N)

theorem threeShiftEdgeBlock23 (ℓ R : ℕ) (A err : Matrix I I ℂ)
    (inv : Matrix Y I ℂ) (basis : Matrix I Y ℂ)
    (moves : (Fin d → Fin N) → Finset (Fin d → Fin N))
    (support : ∀ x y, (inv * (A - err) * basis) x y ≠ 0 → y.2 ∈ moves x.2) :
    let edge := Finset.univ.filter fun x : Y =>
      ∃ y : Y, y.2 ∈ moves x.2 ∧ frequencyBox ℓ R x ≠ frequencyBox ℓ R y
    ∃ B Z : Matrix Y Y ℂ, inv * (A - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank ≤ edge.card ∧
      (∀ x y, B x y = if x ∈ edge then 0 else (inv * (A - err) * basis) x y) := by
  intro edge
  let B : Matrix Y Y ℂ := Matrix.of fun x y =>
    if x ∈ edge then 0 else (inv * (A - err) * basis) x y
  refine ⟨B, inv * (A - err) * basis - B, ?_, ?_, ?_, ?_⟩
  · abel
  · intro x y hxy
    by_cases hx : x ∈ edge
    · simp [B,hx]
    · have hz : (inv * (A - err) * basis) x y = 0 := by
        by_contra hn
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,support x y hn,hxy⟩)
      simp [B,hx,hz]
  · apply Q484.MovingCompare.rank_rows edge
    intro x hx y
    simp [B,hx]
  · intro x y
    rfl

#print axioms threeShiftEdgeBlock23
end Q484.MixedSlots
