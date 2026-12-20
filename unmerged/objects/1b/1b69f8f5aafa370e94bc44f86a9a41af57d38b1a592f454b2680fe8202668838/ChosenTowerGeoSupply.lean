import Q484.HeightFull.ChosenTowerGeoInputs
import Q484.HeightFull.ChosenTowerPlace
import Q484.HeightFull.ChosenTowerRaw
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1400000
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
theorem chosenTowerGeoSupply [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d c eF b₀ a₀ : ℕ) (A₀ α₁ : ℝ)
    (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime]
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (n : ℕ)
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

    {Ab : AbelianVariety L} (Ext : VectorExtension Ab)
    (emb : Ab.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion emb]
    (sec : ∀ i, standardObject Ab emb i ⟶ Ext.total)
    (coef : L) (axisId : Fin Ext.degree)
    (β₀ : ∀ i, killedBy (seq i^(2*r)) (Ab.pointsOver (fields i)) ≃+
      ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (chars : ∀ i, Multiplicative (Fin d → ZMod (seq i^(2*r))) →
      Multiplicative (Fin d → ZMod (seq i^(2*r))) →* (fields i)ˣ)
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ J) (z₀ : I → ℚ)
    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (ha : 0 < α₁)

    (h1 : IsIntegral ℤ Wbase.a₁) (h2 : IsIntegral ℤ Wbase.a₂)
    (h3 : IsIntegral ℤ Wbase.a₃) (h4 : IsIntegral ℤ Wbase.a₄) (h6 : IsIntegral ℤ Wbase.a₆)
    (hw : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) =
      PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    (source : chosenTowerGeoInputs (fun j : J => j.val.1) (fun j : J => j.val.2) r f a b j seq d c eF b₀ a₀ A₀ α₁ ix p Wbase W T₁ n
      place L x τK fields M sub 41 Ext emb sec coef axisId β₀ roots chars L₁ axis z₀) :
    chosenTowerInputs (fun j : J => j.val.1) (fun j : J => j.val.2) r f a b j seq d c eF b₀ a₀ A₀ α₁ ix p Wbase W T₁ n place L x τK fields
      M sub 41 Ext emb sec coef axisId β₀ roots chars L₁ axis z₀ := by

  unfold chosenTowerGeoInputs at source
  unfold chosenTowerInputs
  filter_upwards [source, chosenTowerPlace scale b₀ ha p] with i give core
  run_tac do dbg_trace "LP_TACTIC 78"
  refine @fun nz nb goal use => ?_
  let F := ↥(fields i)
  run_tac do dbg_trace "LP_TACTIC 80"
  letI : NumberField F := towerNumberField L (fields i)
  run_tac do dbg_trace "LP_TACTIC 81"
  letI : IsGalois L F := towerGalois L (fields i)
  let m := seq i
  let N := m^(2*r)
  run_tac do dbg_trace "LP_TACTIC 84"
  letI : NeZero N := nz
  let τ := (τK.comp (fields i).val).restrictScalars ℚ
  let V := ↥(primesOverFinset place (𝓞 F))
  let lab := chosenTowerLabel Ext emb (β₀ i)
  let coord := chosenTowerCoord (N:=N) (F:=F) Ext emb sec coef axisId
  let point := chosenGeneratorPoint ix lab coord (fun a => ((roots i a).val.toMul : F))
  let g₂ := algebraMap ℚ F (Wbase.c₄/12)
  let S := PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T₁ Wbase.b₂))
  let small := fun j => algebraMap ℚ F (z₀ j)
  let σ := fun v : V => algebraMap F (receiveField F p place v)
  let prec := precision α₁ m (Q484.Scales.degree b i (j i))
  let recv := (m:ℝ)*(smoothR m)^(b₀+200)
  run_tac do dbg_trace "LP_TACTIC 96"
  refine @give nz nb goal ?_
  run_tac do dbg_trace "LP_TACTIC 97"
  refine @fun nemp letter bits D G₁ M₁ ii hii hg hdeg hdy hcoeff hD₀ hG hroot hcoord harch hj hm₀ hm₁ hf₀ jet except hbad
    ok good t u₀ tor data D₁ hDM B₁ hB' hM' hD hB₁ bad hbad' hleft incl hf dec Γ plane nn
    D₀ normD charD compD ultraD algD ρ hρ hN hj₀ hc hz hsmall hright geom => ?_
  run_tac do dbg_trace "LP_TACTIC 100"
  letI : ∀ v, NontriviallyNormedField (D₀ v) := normD
  run_tac do dbg_trace "LP_TACTIC 101"
  letI : ∀ v, CharZero (D₀ v) := charD
  run_tac do dbg_trace "LP_TACTIC 102"
  letI : ∀ v, CompleteSpace (D₀ v) := compD
  run_tac do dbg_trace "LP_TACTIC 103"
  letI : ∀ v, IsUltrametricDist (D₀ v) := ultraD
  run_tac do dbg_trace "LP_TACTIC 104"
  letI : ∀ v, NormedAlgebra ℚ_[p] (D₀ v) := algD
  let entries := fun u (y : Multiplicative (Fin d → ZMod N)) => letterCoeff (letter u)
    (rawPsiCoord (point y) n g₂ small t (fun j : J => j.val.1) (fun j : J => j.val.2)
      ix (u₀ y.toAdd) (tor y.toAdd) axis)
  run_tac do dbg_trace "LP_TACTIC 108"
  have actual := chosenTowerRaw (J₀:=jetOrder m) ix lab coord (fun a => ((roots i a).val.toMul : F))
    (fun j : J => j.val.1) (fun j : J => j.val.2) axis n g₂ S small t letter u₀ tor ok except good
    (receiveField F p place) D₀ σ ρ hρ (fun v => incl v ∘ x) prec recv
  run_tac do dbg_trace "LP_TACTIC 111"
  have perPlace (v : V) := core place v (ρ v) (hρ v) Wbase W T₁ h1 h2 h3 h4 h6 hw hflow
    hN ix lab coord (roots i) hroot hcoord n (incl v ∘ x) small t axis (hc v) 39 le_rfl
    (hz v) (hsmall v) letter D (jetOrder m) bits (hright v) τ.toRingHom ii hii G₁ hg hdeg hdy hD₀ hj₀ hG
    (fun y => ok (Multiplicative.ofAdd y)) (except v) (good v) u₀ tor (geom v)
  run_tac do dbg_trace "LP_TACTIC 115"
  obtain ⟨shift,hshift,ht,hraw⟩ := actual perPlace
  run_tac do dbg_trace "LP_TACTIC 116"
  refine @use nemp shift hshift letter bits D G₁ M₁ ii hii hg hdeg hdy hcoeff hD₀ hG hroot hcoord harch hj hm₀ hm₁ hf₀
    jet except hbad ok entries ?_ D₁ hDM B₁ hB' hM' hD hB₁ bad hbad' ?_ incl hf dec Γ plane nn ?_ ?_
  · exact data
  · exact hleft
  · exact ht
  · exact hraw
#print axioms chosenTowerGeoSupply
end Q484.CompareFull.Split

