import Q484.HeightFull.RankStopSectionRows
namespace Q484.Height
open Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
open Q484.Main Q484.HeightFull Q484.FourierCut Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch
attribute [local instance] modeLabelsFintype
local notation "Blk" => CurveBoxBlock I
local notation "S" => (∑ i, Fintype.card (upperMarks (I:=I) i))
theorem rankStopSectionWindowSize {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ i in atTop,
    let N := (seq i)^(2*r)
    let pole := Fintype.card (Option (Bool × I))
    Fintype.card Blk * pole * N ≤ N^2 ∧
    Fintype.card Blk * (1+15*S+15*S)*N ≤ N^2 ∧
    1 ≤ pole ∧ (∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop
    (Fintype.card Blk * Fintype.card (Option (Bool × I)))),
    scale.m_top.eventually (eventually_ge_atTop (Fintype.card Blk * (1+15*S+15*S)))] with i hi hj
  intro N pole
  have h : seq i ≤ N := Nat.le_self_pow (by omega) _
  rw [sq]
  refine ⟨Nat.mul_le_mul_right _ (hi.trans h), Nat.mul_le_mul_right _ (hj.trans h), ?_, ?_⟩
  · exact Fintype.card_pos
  · intro j
    unfold pole
    rw [Fintype.card_option, Fintype.card_option, Fintype.card_prod, Fintype.card_prod]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective
      (fun x : upperMarks j => x.val) Subtype.val_injective)) _
#print axioms rankStopSectionWindowSize
end Q484.Height
