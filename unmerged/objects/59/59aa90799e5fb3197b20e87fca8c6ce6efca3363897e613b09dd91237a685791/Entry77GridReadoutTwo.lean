import Q484.Katz.Entry77GridAxisBase
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.Height Q484.Height.MarkedProjection Q484.Signed.Direct
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F K R : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    [NormedField K] [CharZero K] [Field R] [DecidableEq R]
    [Algebra F ℂ] [IsScalarTower L F ℂ] [CharZero F] [DecidableEq F]
    {N : ℕ} [NeZero N]
variable {D : WeierstrassCurve R}
set_option quotPrecheck false
local notation "ShortE" E:arg => markedShort ((E).c₄/12) ((E).c₆/216)
variable {E₀ E₁ : WeierstrassCurve L}
def Entry77GridReadout.frame (a : Entry77GridReadout L F E₀) :=
  (twistPeriods a.data.Λ a.data.quasi).adjugate

def Entry77GridReadout.ellChart (a : Entry77GridReadout L F E₀) : EllipticChart Entry77Labels :=
  a.data.markedChart (J:=Entry77Labels) (fun _ _ => 0) (fun _ j => Empty.elim j)
    (fun _ j => Empty.elim j) (fun _ j => Empty.elim j) a.hz

def entry77GridReadoutCharts (a₀ : Entry77GridReadout L F E₀) (a₁ : Entry77GridReadout L F E₁) :
    Entry77Axes → EllipticChart Entry77Labels :=
  fun i => i.1.elim a₀.ellChart (fun _ => a₁.ellChart)

theorem entry77GridReadoutTwo {d : ℕ} [E₀.IsElliptic] [E₁.IsElliptic]
    (h : Fin d ≃ Letter Unit) (σ : F →+* K)
    (a₀ : Entry77GridReadout L F E₀) (a₁ : Entry77GridReadout L F E₁)
    (ha₀ : Nat.card (killedBy N ((ShortE E₀).baseChange F).Point) = N^2)
    (ha₁ : Nat.card (killedBy N ((ShortE E₁).baseChange F).Point) = N^2)
    (U V : WeierstrassCurve K) [U.IsElliptic] [V.IsElliptic]
    (coeff₀ : Entry77GridShortCoeffs E₀ σ U) (coeff₁ : Entry77GridShortCoeffs E₁ σ V)
    (f₀ : killedBy N U.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (f₁ : killedBy N V.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b₀ b₁ : D.toAffine.Point → K)
    (law₀ : JetModelSlopeLaw D U f₀ b₀) (law₁ : JetModelSlopeLaw D V f₁ b₁)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2) :

    (∀ j, entry77GridReadoutCharts a₀ a₁ (none,j) = entry77GridReadoutCharts a₀ a₀ (none,j)) ∧
    (∃ e, Entry77GridModel h σ U f₀ b₀ a₀.frame (fun _ => a₀.frame)
      (algebraMap F ℂ) (entry77GridReadoutCharts a₀ a₀) e) ∧
    (∃ e, Entry77GridModel h σ V f₁ b₁ a₀.frame (fun _ => a₁.frame)
      (algebraMap F ℂ) (entry77GridReadoutCharts a₀ a₁) e) ∧
    ∃ basis : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point,
      ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
      GridManyValues (algebraMap F ℂ) w (periodForms (manyPairIndex h)
        (manyPairPeriod h a₀.frame (fun _ => a₁.frame)) (fun _ => false))
        (entry77GridReadoutCharts a₀ a₁) (entry77GridArg x) →
      let P := fun i => basis (entry77GridColumn h x.toAdd (none,i))
      (∀ i, (P i).val ≠ 0) ∧
      (∀ i, σ (w.W (none,i)) = affineCoords U.toAffine (P i).val false + U.b₂/12) ∧
      (∀ i, σ (w.W' (none,i)) = 2*affineCoords U.toAffine (P i).val true +
        U.a₁*affineCoords U.toAffine (P i).val false + U.a₃) ∧
      (∀ i, σ (w.B (none,i)) = b₀ (f₀ (P i)).val)
      := by
  letI := σ.toAlgebra
  exact entry77GridModelTwo h card
    (entry77GridAxisBase E₀ a₀ ha₀ U coeff₀ f₀ b₀ law₀)
    (entry77GridAxisBase E₁ a₁ ha₁ V coeff₁ f₁ b₁ law₁)

#print axioms entry77GridReadoutTwo
end
end Q484.Katz
