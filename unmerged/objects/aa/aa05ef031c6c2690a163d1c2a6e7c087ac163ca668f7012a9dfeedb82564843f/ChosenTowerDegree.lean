import Q484.HeightFull.ChosenPsiBounds
import Q484.HeightFull.ChosenStageJoint
import Q484.HeightFull.ChosenTowerLabel
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
local notation "J" => (PairIndex I)
open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
open Q484.HeightGrid.Direct Q484.ReceivingFull Q484.PositiveSection

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.IntegralTorus Q484.HeightFull
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
theorem chosenTowerDegree [Nonempty (MarkParam I J)] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    {N m : ℕ} [NeZero N] (ix : Fin d ≃ Col I J) (row col : J → I)
    {Ab : AbelianVariety L} (Ext : VectorExtension Ab)
    (emb : Ab.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion emb]
    (sec : ∀ i, standardObject Ab emb i ⟶ Ext.total)
    (coef : L) (axisId : Fin Ext.degree)
    (β₀ : killedBy N (Ab.pointsOver F) ≃+ ZMod N × ZMod N)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (n : ℕ)
    {L₁ : PsiAxis I → Type} (axis : Sigma L₁ ≃ J)
    (letter : BoundedFrequency d m → MvPolynomial (Unit × P L₁) F)
    (small : I → F) (cut : ℕ) {Ccut P₀ : ℝ}
    (hcut : cut + jetOrder m ≤ ⌈Ccut*P₀⌉₊ + jetOrder m) :
    let basis := chosenTowerLabel Ext emb β₀
    let coord := chosenTowerCoord (N:=N) (F:=F) Ext emb sec coef axisId
    let g₂ := algebraMap ℚ F (Wbase.c₄/12)
    let series := fun u => psiChartSeries g₂ n row col
      (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T₁ Wbase.b₂))) axis (letter u)
    let terms := fun u => chosenTotalTerms (series u)
    let q := fun u => chosenTotalCoeff (series u)
    let point := chosenGeneratorPoint ix basis coord (fun a => ((root a).val.toMul : F))
    let poly := fun u y k => jetCut ((chosenPsiSeries ix row col (chosenGeneratorField (n:F) g₂) (point y)
      (terms u) (q u) chosenTotalIndex k).layer small) cut
    let D₀ := cut + jetOrder m
    (∀ u y k, (∑ t, k t) ≤ jetOrder m → (poly u y k).totalDegree ≤ D₀) ∧
    D₀ ≤ ⌈Ccut*P₀⌉₊ + jetOrder m ∧
    (∀ u (y : Fin d → ZMod N) k, (∑ t, k t) ≤ jetOrder m →
      (poly u (Multiplicative.ofAdd y) k).totalDegree ≤ D₀) := by
  intro basis coord g₂ series terms q point poly D₀
  have hd : ∀ u y k, (∑ t, k t) ≤ jetOrder m → (poly u y k).totalDegree ≤ D₀ :=
    fun u y k hk => chosenPsiDegree ix row col (chosenGeneratorField (n:F) g₂)
      (point y) (terms u) (q u) chosenTotalIndex small cut k hk
  exact ⟨hd,hcut,fun u y => hd u (Multiplicative.ofAdd y)⟩
#print axioms chosenTowerDegree
end Q484.CompareFull.Split
