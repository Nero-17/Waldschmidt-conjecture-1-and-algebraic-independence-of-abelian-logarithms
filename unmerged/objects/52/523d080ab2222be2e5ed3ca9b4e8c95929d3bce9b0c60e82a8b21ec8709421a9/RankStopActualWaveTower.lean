import Q484.HeightFull.RankStopMassTower
import Q484.HeightFull.RankStopTowerPeriods
import Q484.HeightFull.RankStopTowerLaws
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
theorem rankStopActualWaveTower [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (A₀ cA cM α₁ : ℝ) (ha : 0 < α₁) (hex : 0 < exponent d (2*r))
    (hA : 0 ≤ A₀) (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime]
    (hc₀ : 0 < gridDenominator row col r f a) {A : ℝ} (ha' : 43 ≤ A) (hA' : A+1 ≤ cA) 
    (p₁ u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (D : WeierstrassCurve.Affine ℤ) (W T₁ : PowerSeries ℚ)
    (hw₀ : LongWEquation (D.map (Int.castRingHom ℚ)) W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField (D.map (Int.castRingHom ℚ)) W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n)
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
    (arch : MarkedArchClassical Ext emb sec coef (algebraMap ℚ L ((D.c₄ : ℚ)/12)))
    (deg : Ext.degree = 1) (hc : coef ≠ 0)
    (hs : ∀ i, sec i ≫ Ext.projection = standardMap Ab emb i)
    (hζ : ∀ u, arch.S u ≠ 0 → HasDerivAt arch.ζ (-arch.X u) u)
    (hΩmat : (twistPeriods arch.Λ arch.quasi).det = twistTau)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    [∀ i, NeZero (seq i^(2*r))]
    (cop : ∀ᶠ i in atTop, n.Coprime (seq i^(2*r)))
    (he : ∀ᶠ i in atTop, (τK.comp (fields i).val) ((roots i 1).val.toMul : fields i) =
      Complex.exp (2 * Real.pi * Complex.I / (seq i^(2*r) : ℕ))) :
    let g₂ := algebraMap ℚ L ((D.c₄ : ℚ)/12)
    let Wbase : WeierstrassCurve ℚ := D.map (Int.castRingHom ℚ)
    let U := (twistPeriods arch.Λ arch.quasi).adjugate
    let hΩ : U.det ≠ 0 := (twist_det _ hΩmat).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let Ω := canonicalFrame U hΩ
    let periods := arch.periods
    let curve := chosenTowerChart («J»:=K₀) Ext emb sec coef g₂ arch hζ
    let hU := (rankStopActualPeriod arch hΩmat).1
    let hdet := (rankStopActualPeriod arch hΩmat).2.1
    let ha₀ := (rankStopActualPeriod arch hΩmat).2.2.1
    let hb₀ := (rankStopActualPeriod arch hΩmat).2.2.2
    let simple := (rankStopActualChart («J»:=K₀) arch hζ).1
    let zeros := (rankStopActualChart («J»:=K₀) arch hζ).2
    let chars := rankStopTowerChars roots d
    rankStopTowerData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars →
    rankStopMassData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut := by
  intro g₂ Wbase U hΩ Ω periods curve hU hdet ha₀ hb₀ simple zeros chars supply
  have hg₂ : algebraMap ℚ L (Wbase.c₄ / 12) = g₂ := by
    simp [Wbase, g₂, WeierstrassCurve.map_c₄]
  exact rankStopMassTower row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars g₂ arch deg hc hs hζ (rankStopTowerPeriods arch hΩmat) hg₂ rfl fw (rankStopTowerLaws roots d τK cop he) supply
#print axioms rankStopActualWaveTower
end Q484.CompareFull.Split
