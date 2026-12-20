import Q484.JointCrystal.Entry73Real19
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
open Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
theorem entry73Anchor19 [IsGalois K D] [IsAlgClosed D] [IsScalarTower K D ℂ] (g₂ g₃ : Bool → K)
    (M₀ M₁ : ManyNodeVectorModel K)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (hl₀ : d₀.Λ = D₀.Λ)
    (aff₀ : ∀ z, D₀.S z ≠ 0 → ∃ h, d₀.exp z = .some (D₀.X z) (D₀.Y z/2) h)
    [(markedShort (g₂ false) (g₃ false)).IsElliptic]
    (deriv₀ : ∀ z, D₀.S z ≠ 0 → HasDerivAt D₀.ζ (-D₀.X z) z)
    (wp₀ : D₀.X = FW.wp D₀.periods) (orient₀ : 0 < (D₀.periods.a / D₀.periods.b).im)
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (hl₁ : d₁.Λ = D₁.Λ)
    (aff₁ : ∀ z, D₁.S z ≠ 0 → ∃ h, d₁.exp z = .some (D₁.X z) (D₁.Y z/2) h)
    (deriv₁ : ∀ z, D₁.S z ≠ 0 → HasDerivAt D₁.ζ (-D₁.X z) z)
    (wp₁ : D₁.X = FW.wp D₁.periods) (orient₁ : 0 < (D₁.periods.a / D₁.periods.b).im)
    (u : M₁.A.pointsOver ℂ ≃+ (((markedShort (g₂ true) (g₃ true)).baseChange D).baseChange ℂ).Point)
    (b : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (law : ∀ z, d₁.exp z = u (D₁.projC z))
    (cast : ∀ a, u (restrictPoints M₁.A.variety (fieldTowerArrow K D ℂ) a) =
      complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b a))
    (P : I → M₁.A.points) (ind : LinearIndependent ℤ P)
    (hb : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
          ∀ (g : D ≃ₐ[K] D) y, b (g • y) = g • b y)
    (comp : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 2 ≤ m ∧ k ∣ m ∧ ∀ n : ℕ, 0 < n → m ∣ n →
    ∃ chart : WindowTowerChart (M₀.A.pointsOver ℂ × M₁.A.pointsOver ℂ) I,
    (∀ j, SigmaPeriods D₀.S (chart.Λ (.inr (false,j))) (chart.η (.inr (false,j)))) ∧
    (∀ j, SigmaPeriods D₁.S (chart.Λ (.inr (true,j))) (chart.η (.inr (true,j)))) ∧
    (∀ j k, chart.Λ (.inr (false,j)) k = FW.period D₀.periods k) ∧
    (∀ j k, chart.Λ (.inr (true,j)) k = FW.period D₁.periods k) ∧
    ∃ (g : I ⊕ (Bool × Fin 2) → K) (ys : ∀ i, Lab i → K),
    (∀ i, algebraMap K ℂ (g i) = (chart.chart i).g₂) ∧
    (∀ i j, algebraMap K ℂ (ys i j) = (chart.chart i).Y ((chart.chart i).q i j)) ∧
    (∀ i (j : upperMarks i), complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D
      (b (restrictPoints M₁.A.variety (fieldPointArrow K D) (n • P j.val))) =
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
  obtain ⟨m,hm,hd,sel⟩ := entry73Real19 g₂ g₃ M₀ M₁ D₀ d₀ hl₀ aff₀ deriv₀ wp₀ orient₀
    D₁ d₁ hl₁ aff₁ deriv₁ wp₁ orient₁ u b law cast P ind hb comp k hk
  refine ⟨m,hm,hd,?_⟩
  intro n hn hmn
  obtain ⟨chart,rest⟩ := sel n hn hmn
  have saved := rest
  obtain ⟨g,ys,hg,hy,mark,data,e₀,e₁,ei,l₀,l₁,li,q₀,q₁,tail⟩ := rest
  refine ⟨chart,?_,?_,?_,?_,saved⟩
  · intro j
    rw [l₀ j, hl₀, q₀ j]
    exact D₀.h
  · intro j
    rw [l₁ j, hl₁, q₁ j]
    exact D₁.h
  · intro j a
    rw [l₀ j, hl₀]
    exact D₀.eq a
  · intro j a
    rw [l₁ j, hl₁]
    exact D₁.eq a
#print axioms entry73Anchor19
end Q484.JointCrystal
