import Q484.HeightFull.RankStopMassData
import Q484.HeightFull.ChosenActualMassOrbit
import Q484.HeightFull.RankStopPaidMatrixData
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
theorem rankStopMassSequence (givenOrbit : positiveOrbitStatement) [Nonempty (MarkParam I J)]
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
    (matrix :
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)

    let F := ↥(fields i)
    letI : NumberField F := towerNumberField L (fields i)
    letI : IsGalois L F := towerGalois L (fields i)
    letI : Fintype (F ≃ₐ[L] F) := Fintype.ofFinite _
    let τ := (τK.comp (fields i).val).restrictScalars ℚ
    ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈X m^3⌉₊)],

    let k := 2*r
    let N := m^k
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J₁ := ⌈(m:ℝ)*smoothR m^20⌉₊
    let G := Multiplicative (Fin d → ZMod N)
    let M₀ := M i
    let S := sub i
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    let U₀ := fun _ : Fin k => M₀
    S.index = m ∧ (∀ [Fintype S], sampledBounds (globalFullTransform U₀ h) m k N S) ∧
    chosenStageModelData ix row col r f a 5 Ω U hΩ hU power m S (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) )
    (imag : L) (himag : algebraMap L ℂ imag = Complex.I)
    (size : letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
            ∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
              Q484.Division.rootDiscr (fields t) ≤ (seq t : ℝ)^eF)
    (Ccut : ℝ) (hcut₀ : 1 ≤ Ccut) (hcA : A+16 ≤ cA) (hcW : ((C+131:ℕ):ℝ) ≤ cA)
    (hs : ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside) (hc : ((u₀+50:ℕ):ℝ) ≤ C₁)
    (ht : max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ))
    (hb : cA+2 ≤ budget) (he : cA+4 ≤ E)
    (run : rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside)
    (data : rankStopMassData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut) :
    ChosenOrbitSequenceAt row col r f a p x seq := by
  have chosenActualMassOrbit := givenOrbit
  unfold positiveOrbitStatement at chosenActualMassOrbit
  refine rankStopWaveSequence row col r f a scale hr hd hex (eF+1) C 1 cM cA E budget α₁ ha
    hcW hb he place (L:=L) x ?_
  letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
  letI : ∀ t, IsGalois L (fields t) := fun t => towerGalois L (fields t)
  unfold rankStopMassData at data
  filter_upwards [rankStopActualField imag himag τK fields seq eF size, rankStopActualAux scale r,
    matrix, data, chosenActualMassOrbit row col r f a b j seq d power budget C₁ E Cside run scale hr hd c C eF 1 A₀ cA cM α₁ ha hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ Ccut hcut₀ hcA hcW hs hc ht] with i field aux ready give orbit
  have h := @ready aux.1 aux.2
  refine @give aux.1 aux.2 (ChosenOrbitDataAt row col r f a (2*r) d (eF+1) 3 1 ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x (seq i) (Q484.Scales.degree b i (j i)) (2*(gridZ (seq i))⁻¹)) ?_
  exact @orbit Base _ _ place _ _ _ L _ _ _ E₀ _ _ x (fields i) _ _ (baseAlg i) _ (fin i)
    field.2.2.2.1 (towerGalois L (fields i)) (Fintype.ofFinite _) aux.1 aux.2
    imag himag field.2.1 ((τK.comp (fields i).val).restrictScalars ℚ) field.2.2.1
    (M i) (sub i) h.1 h.2.1 h.2.2
#print axioms rankStopMassSequence
end Q484.CompareFull.Split

