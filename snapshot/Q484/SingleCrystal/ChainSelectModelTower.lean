import Q484.SingleCrystal.ChainSelectMarkedTower
import Q484.SingleCrystal.ChainSelectLabelY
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

open Q484.Height.SigmaPeriods
theorem chainSelectModelTower [IsScalarTower K D ℂ] (g₂ g₃ : Bool → K)
    (M₀ M₁ : ManyNodeVectorModel K)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (hl₀ : d₀.Λ = D₀.Λ)
    (aff₀ : ∀ z, D₀.S z ≠ 0 → ∃ h, d₀.exp z = .some (D₀.X z) (D₀.Y z/2) h)
    (zero₀ : ∀ z, D₀.S z = 0 ↔ d₀.exp z = 0)
    [(markedShort (g₂ false) (g₃ false)).IsElliptic]
    (deriv₀ : ∀ z, D₀.S z ≠ 0 → HasDerivAt D₀.ζ (-D₀.X z) z)
    (wp₀ : D₀.X = FW.wp D₀.periods) (orient₀ : 0 < (D₀.periods.a / D₀.periods.b).im)
    (compact₀ : FW.RainerCompact D₀.periods)
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (hl₁ : d₁.Λ = D₁.Λ)
    (aff₁ : ∀ z, D₁.S z ≠ 0 → ∃ h, d₁.exp z = .some (D₁.X z) (D₁.Y z/2) h)
    (zero₁ : ∀ z, D₁.S z = 0 ↔ d₁.exp z = 0)
    (deriv₁ : ∀ z, D₁.S z ≠ 0 → HasDerivAt D₁.ζ (-D₁.X z) z)
    (wp₁ : D₁.X = FW.wp D₁.periods) (orient₁ : 0 < (D₁.periods.a / D₁.periods.b).im)
    (compact₁ : FW.RainerCompact D₁.periods)
    (legendre : MarkedArchClassical.classicalLegendreRelation) (dlmf : MarkedArchClassical.DlmfZetaPrime)
    (u : M₁.A.pointsOver ℂ ≃+ (((markedShort (g₂ true) (g₃ true)).baseChange D).baseChange ℂ).Point)
    (b : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (law : ∀ z, d₁.exp z = u (D₁.projC z))
    (cast : ∀ a, u (restrictPoints M₁.A.variety (fieldTowerArrow K D ℂ) a) =
      complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b a))
    (P : I → M₁.A.points) (ind : LinearIndependent ℤ P)
    (f : M₁.A.points →+ (markedShort (g₂ true) (g₃ true)).Point)
    (ground : ∀ y, b (restrictPoints M₁.A.variety (fieldPointArrow K D) y) =
      abscissaPoint (markedShort (g₂ true) (g₃ true)) (algebraMap K D) (f y))
    (avoid : ∀ i, markedX (f (P i)) ≠ 0 ∧ markedY (f (P i)) ≠ 0) :
    ∃ chart : WindowTowerChart (M₀.A.pointsOver ℂ × M₁.A.pointsOver ℂ) I,
    ∃ (g : I ⊕ (Bool × Fin 2) → K) (ys : ∀ i, Lab i → K),
    (∀ i, algebraMap K ℂ (g i) = (chart.chart i).g₂) ∧
    (∀ i j, algebraMap K ℂ (ys i j) = (chart.chart i).Y ((chart.chart i).q i j)) ∧
    (∀ i (j : upperMarks i), complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D
      (b (restrictPoints M₁.A.variety (fieldPointArrow K D) (P j.val))) =
        d₁.exp ((chart.chart (.inl i)).q (.inl i) j)) ∧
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
  choose z hz using fun i => D₁.onto (restrictPoints M₁.A.variety (fieldPointArrow K ℂ) (P i))
  obtain ⟨hx,hy,_,ey⟩ := chainSelectLabelY M₁ D₁ u b d₁ law cast aff₁ zero₁ f ground P z hz avoid
  obtain ⟨chart,hgm,hq,hY,hp,hg₀,hg₁,rest⟩ :=
    chainSelectMarkedTower g₂ g₃ M₀ M₁ D₀ d₀ hl₀ aff₀ zero₀ deriv₀ wp₀ orient₀ compact₀
      D₁ d₁ hl₁ aff₁ zero₁ deriv₁ wp₁ orient₁ compact₁ legendre dlmf u b law cast P ind z hz hx hy
  refine ⟨chart,Sum.elim (fun _ => g₂ true) (fun a => g₂ a.1),
    marks (fun (i : I) (j : upperMarks i) => markedY (f (P j.val))),?_,?_,hp,rest⟩
  · rintro (i | ⟨_ | _,j⟩)
    · exact (hgm i).symm
    · exact (hg₀ j).symm
    · exact (hg₁ j).symm
  · rintro (i|k) j
    · rw [hY,hq]
      exact ey j.val
    · exact Empty.elim j
#print axioms chainSelectModelTower
end Q484.JointCrystal
