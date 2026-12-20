import Q484.HeightFull.PicIdealChartAdd
namespace Q484.Height
open scoped Classical
local instance picIdealActualPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Regularity of the elliptic addition morphism on the two standard charts,
expressed on rational points by clearing denominators on a principal neighbourhood. -/
def rankProjectiveRegularAddition : Prop :=
  ∀ (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes), W.Δ ≠ 0 →
    let X := bernardiActualX W p.val
    let Y : bernardiFibre W p → ℚ_[p.val] := fun a => if a = 0 then 1 else bernardiActualY W p.val a
    let Z : bernardiFibre W p → ℚ_[p.val] := fun a => if a = 0 then 0 else 1
    ∀ a b : bernardiFibre W p, ∃ i j k : Bool,
      PicIdealAddChart X (if i then Y else Z) (if i then Z else Y)
        (if j then Y else Z) (if j then Z else Y) (if k then Y else Z) (if k then Z else Y) a b

theorem rankAdditionOfRegular (reg : rankProjectiveRegularAddition) : rankAdditionSource := by
  intro W p hW
  letI := rankProjectiveTopology W p
  let X := bernardiActualX W p.val
  let Y : bernardiFibre W p → ℚ_[p.val] := fun a => if a = 0 then 1 else bernardiActualY W p.val a
  let Z : bernardiFibre W p → ℚ_[p.val] := fun a => if a = 0 then 0 else 1
  have ht (i : Bool) : rankProjectiveTopology W p =
      rankConeTopology X (if i then Y else Z) (if i then Z else Y) := by
    cases i
    · exact picIdealConeSwap X Y Z
    · rfl
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  obtain ⟨i,j,k,h⟩ := reg W p hW a b
  exact picIdealChartAdd X _ _ _ _ _ _ a b (ht i) (ht j) (ht k) h
#print axioms rankAdditionOfRegular
end Q484.Height
