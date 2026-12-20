import Q484.HeightFull.RankStopTowerData
import Q484.HeightFull.RankStopMassData
import Q484.HeightFull.ChosenActualConjugates
import Q484.HeightFull.RankStopPaidFieldData
import Q484.HeightFull.RankStopPaidSupply
import Q484.HeightFull.RankStopActualField
import Q484.HeightFull.RankStopActualAux
import Q484.HeightFull.RankStopWaveChoice
import Q484.HeightFull.ChosenJointMassPaid
import Q484.HeightFull.ChosenStageJoint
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
theorem rankStopMassTower [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (A₀ cA cM α₁ : ℝ) (ha : 0 < α₁) (hex : 0 < exponent d (2*r))
    (hA : 0 ≤ A₀) (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime]
    (hc₀ : 0 < gridDenominator row col r f a) {A : ℝ} (ha' : 43 ≤ A) (hA' : A+1 ≤ cA) 
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (p₁ u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hp : 1 ≤ p₁) (hv : 154 ≤ v₀) (s₀ : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    {K : Type} [Field K] [Algebra L K]
    (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    [baseAlg : ∀ t, Algebra Base (fields t)]
    (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
    (Ccut : ℝ)
    {Ab : AbelianVariety L} (Ext : VectorExtension Ab)
    (emb : Ab.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion emb]
    (sec : ∀ i, standardObject Ab emb i ⟶ Ext.total)
    (coef : L) (axisId : Fin Ext.degree)
    (β₀ : ∀ i, killedBy (seq i^(2*r)) (Ab.pointsOver (fields i)) ≃+
      ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (chars : ∀ i, Multiplicative (Fin d → ZMod (seq i^(2*r))) →
      Multiplicative (Fin d → ZMod (seq i^(2*r))) →* (fields i)ˣ)
    (g₂ : L) (arch : MarkedArchClassical Ext emb sec coef g₂)
    (deg : Ext.degree = 1) (hc : coef ≠ 0)
    (hs : ∀ i, sec i ≫ Ext.projection = standardMap Ab emb i)
    (hζ : ∀ u, arch.S u ≠ 0 → HasDerivAt arch.ζ (-arch.X u) u)
    (hper : ∀ v : ℤ × ℤ, Ω (v.1,v.2) = (arch.Λ v,arch.quasi v))
    (hg₂ : algebraMap ℚ L (Wbase.c₄ / 12) = g₂)
    (heq : curve = chosenTowerChart («J» := K₀) Ext emb sec coef g₂ arch hζ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    [∀ i, NeZero (seq i^(2*r))]
    (laws : ∀ᶠ i in atTop,
      let N := seq i^(2*r)
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField L (fields i)
      let τ := (τK.comp (fields i).val).restrictScalars ℚ
      let ζ : F := (roots i 1).val.toMul
      n.Coprime N ∧ Function.Injective (chars i) ∧
      (∀ x y, (chars i x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      τ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ^N = 1)
    (supply : rankStopTowerData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars) :
    rankStopMassData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut := by
  subst curve
  unfold rankStopMassData
  unfold rankStopTowerData at supply
  filter_upwards [laws,supply] with i law give
  refine @fun nz nb goal use => ?_
  let F := ↥(fields i)
  letI : NumberField F := towerNumberField L (fields i)
  letI : IsGalois L F := towerGalois L (fields i)
  letI : NeZero (seq i^(2*r)) := nz
  let τ := (τK.comp (fields i).val).restrictScalars ℚ
  have ht : ∀ a : L, τ (algebraMap L F a) = algebraMap L ℂ a := fun a =>
    (τK.comp (fields i).val).commutes a
  have cg := chosenActualConjugates («J» := K₀) Ext emb sec coef g₂ arch axisId deg hc hs hζ Ω hper τ ht
    (β₀ i) (roots i) Wbase hg₂
  refine @give nz nb goal ?_
  refine @fun recvHeight nemp shift hshift L₁ => ?_
  letI : Nonempty (↥(primesOverFinset place (𝓞 F))) := nemp
  exact use ((roots i 1).val.toMul : F) (chars i) law.2.1 law.2.2.1 law.2.2.2.1 law.2.2.2.2
    (chosenTowerLabel Ext emb (β₀ i)) (chosenTowerCoord (N:=seq i^(2*r)) (F:=F) Ext emb sec coef axisId)
    (roots i) law.1 arch.expV cg.1 ℂ recvHeight (fw F) shift hshift cg.2 (L₁:=L₁)
#print axioms rankStopMassTower
end Q484.CompareFull.Split
