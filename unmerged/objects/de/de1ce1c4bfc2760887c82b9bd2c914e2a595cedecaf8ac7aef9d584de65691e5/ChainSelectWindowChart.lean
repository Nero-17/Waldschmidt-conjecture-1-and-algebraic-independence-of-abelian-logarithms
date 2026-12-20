import Q484.SingleCrystal.ChainWindowTowerChart
import Q484.SingleCrystal.ChainWindowChart
import Q484.JointCrystal.ManyNodeFrameDoubleGrid
import Q484.SingleCrystal.ChainSelectMark
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open Q484.HeightGrid Q484.Upper WeierstrassCurve.Affine
open Q484.Geometry Q484.AddChange Q484.Local CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I K D : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Algebra K ℂ]
  [Field D] [Algebra K D] [Algebra D ℂ] [DecidableEq D]
local notation "Lab" => Labels (upperMarks (I:=I))

theorem chainSelectWindowChart (g₂ g₃ : Bool → K)
    (M₀ M₁ : ManyNodeVectorModel K)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (hl₀ : d₀.Λ = D₀.Λ)
    (aff₀ : ∀ z, D₀.S z ≠ 0 → ∃ h, d₀.exp z = .some (D₀.X z) (D₀.Y z/2) h)
    (zero₀ : ∀ z, D₀.S z = 0 ↔ d₀.exp z = 0)
    (C₀ : EllipticChart Lab)
    (hs₀ : C₀.S = D₀.S) (hx₀ : C₀.X = D₀.X) (hy₀ : C₀.Y = D₀.Y) (hz₀ : C₀.ζ = D₀.ζ)
    (slope₀ : ∀ i j, C₀.s i j = -2 * C₀.X (C₀.q i j) / C₀.Y (C₀.q i j))
    (wp₀ : D₀.X = FW.wp D₀.periods) (orient₀ : 0 < (D₀.periods.a / D₀.periods.b).im)
    (compact₀ : FW.RainerCompact D₀.periods)
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (hl₁ : d₁.Λ = D₁.Λ)
    (aff₁ : ∀ z, D₁.S z ≠ 0 → ∃ h, d₁.exp z = .some (D₁.X z) (D₁.Y z/2) h)
    (zero₁ : ∀ z, D₁.S z = 0 ↔ d₁.exp z = 0)
    (C₁ : EllipticChart Lab)
    (hs₁ : C₁.S = D₁.S) (hx₁ : C₁.X = D₁.X) (hy₁ : C₁.Y = D₁.Y) (hz₁ : C₁.ζ = D₁.ζ)
    (slope₁ : ∀ i j, C₁.s i j = -2 * C₁.X (C₁.q i j) / C₁.Y (C₁.q i j))
    (wp₁ : D₁.X = FW.wp D₁.periods) (orient₁ : 0 < (D₁.periods.a / D₁.periods.b).im)
    (compact₁ : FW.RainerCompact D₁.periods)
    (legendre : MarkedArchClassical.classicalLegendreRelation) (dlmf : MarkedArchClassical.DlmfZetaPrime)
    {H : Type*} [AddCommGroup H] (P : I → H) (ind : LinearIndependent ℤ P)
    (φ : ∀ _ : I, M₁.A.pointsOver ℂ →+ H)
    (labels : ∀ i (j : upperMarks i), φ i (D₁.projC (C₁.q (.inl i) j)) = P j.val) :
    let left := windowTowerSource D₀ C₀ hs₀ hx₀ hy₀ hz₀ wp₀ orient₀ legendre dlmf compact₀
    let right := windowTowerSource D₁ C₁ hs₁ hx₁ hy₁ hz₁ wp₁ orient₁ legendre dlmf compact₁
    let chart := chainWindowTowerChart left right P ind φ labels
    ∃ data : ∀ i, WindowChart (chart.chart i) (chart.periods i) (chart.Λ i) (chart.η i) i
      (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) D,
    (∀ j x, (data (.inr (false,j))).u x = d₀.exp x) ∧
    (∀ j x, (data (.inr (true,j))).u x = d₁.exp x) ∧
    (∀ i x, (data (.inl i)).u x = d₁.exp x) ∧
    (∀ j, chart.Λ (.inr (false,j)) = d₀.Λ) ∧
    (∀ j, chart.Λ (.inr (true,j)) = d₁.Λ) ∧
    (∀ i, chart.Λ (.inl i) = d₁.Λ) ∧
    (∀ j, chart.η (.inr (false,j)) = D₀.quasi) ∧
    (∀ j, chart.η (.inr (true,j)) = D₁.quasi) ∧
    (∀ j, (chart.chart (.inr (false,j))).ζ = D₀.ζ) ∧
    (∀ j, (chart.chart (.inr (true,j))).ζ = D₁.ζ) ∧
    (∀ i, (chart.chart (.inl i)).ζ = D₁.ζ) ∧
    (∀ i : I, (chart.chart (.inl i)).S = D₁.S) ∧
    (chart.chart (.inr (false,0))).S = D₀.S ∧
    (chart.chart (.inr (true,0))).S = D₁.S ∧
    (chart.chart (.inr (false,0))).X = D₀.X ∧
    (chart.chart (.inr (true,0))).X = D₁.X ∧
    (chart.chart (.inr (false,0))).Y = D₀.Y ∧
    (chart.chart (.inr (true,0))).Y = D₁.Y ∧
    (∀ i : I, chart.η (.inl i) = D₁.quasi) := by
  intro left right chart
  let c₀ (i) : WindowChart C₀ D₀.periods D₀.Λ D₀.quasi i (markedShort (g₂ false) (g₃ false)) D :=
    ⟨left.fwData i,D₀.U₀,by rw [hs₀,hx₀,hy₀,hz₀]; exact D₀.disc,d₀.exp,
      by rw [hs₀,hx₀,hy₀]; exact aff₀,by rw [hs₀]; exact zero₀,slope₀ i,
      by rw [← hl₀]; exact d₀.exactness,d₀.hexp⟩
  let c₁ (i) : WindowChart C₁ D₁.periods D₁.Λ D₁.quasi i (markedShort (g₂ true) (g₃ true)) D :=
    ⟨right.fwData i,D₁.U₀,by rw [hs₁,hx₁,hy₁,hz₁]; exact D₁.disc,d₁.exp,
      by rw [hs₁,hx₁,hy₁]; exact aff₁,by rw [hs₁]; exact zero₁,slope₁ i,
      by rw [← hl₁]; exact d₁.exactness,d₁.hexp⟩
  let data : ∀ i, WindowChart (chart.chart i) (chart.periods i) (chart.Λ i) (chart.η i) i
      (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) D
    | .inl i => c₁ (.inl i)
    | .inr (false,j) => c₀ (.inr (false,j))
    | .inr (true,j) => c₁ (.inr (true,j))
  exact ⟨data,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => hl₀.symm,
    fun _ => hl₁.symm,fun _ => hl₁.symm,fun _ => rfl,fun _ => rfl,fun _ => hz₀,
    fun _ => hz₁,fun _ => hz₁,fun _ => hs₁,hs₀,hs₁,hx₀,hx₁,hy₀,hy₁,fun _ => rfl⟩
#print axioms chainSelectWindowChart
end Q484.JointCrystal
