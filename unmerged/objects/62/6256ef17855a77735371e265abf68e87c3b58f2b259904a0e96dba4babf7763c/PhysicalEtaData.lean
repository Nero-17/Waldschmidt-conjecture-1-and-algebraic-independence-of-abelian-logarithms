import Q484.SignedFull.PhysicalEtaSite
import Q484.SignedFull.PhysicalEtaScale
import Q484.SignedFull.SingleStationMass
import Q484.SignedFull.SingleArchBudget
namespace Q484.HeightGrid
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
theorem physicalEtaData
    {h m₀ N₂ s₀ : ℕ} {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [DecidablePred (pairedProlongation (F := F) L)]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (cut jetDegree k₁ : ℕ)
    {u : ℕ} {p c ℓ J₀ A q c₁ j gain rad br dr precision charge : ℝ}
    (hg : 0 < gain) (hr : 2 ≤ rad) (hbr : br ≤ dr)
    (hu : 1 ≤ u) (hcost : charge ≤ gain * rad ^ (br - 1))
    (hwidth : 0 < Fintype.card (sliceData h m₀ N₂ s₀))
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hP : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ σ i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2 : ℝ)^p)
    (hC : ∀ σ w, nodeMass σ 1 (coefficients row col r f a F w) ≤ (2 : ℝ)^c)
    (hL : ((t*d+1:ℕ) : ℝ) ≤ (2 : ℝ)^ℓ) (hJ : p + ℓ*((cut+jetDegree:ℕ):ℝ) ≤ J₀)
    (hA : 1 + max 0 (J₀ + (c + ℓ * fixedDegree row col r f a)) ≤ A)
    (hframe : ∀ x y, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) 1 ((shearPoly row col).adjugate x k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k y‖ ≤ (2 : ℝ)^q)
    (hcard : (Fintype.card (Col I J) : ℝ) ≤ (2 : ℝ)^c₁)
    (hj : J₀ + (c₁ + (q + ℓ * frameDegree row col)) * ((2*r : ℕ) : ℝ) ≤ j)
    (hspace : 3 * ((t:ℝ) * (u+A)) ≤ 2 * (gain * rad ^ (br - 1)))
    (hframeCost : j ≤ 2 * (gain * rad ^ (br - 1)))
    (hk : 3 * (gain * rad ^ dr) + 1 ≤ (k₁:ℝ)^4)
    (hp : 2 * (gain * rad ^ dr) + 1 ≤ precision) :
    let radius := ((2:ℝ)^(k₁^4))⁻¹
    let η := (2:ℝ)^(-2 * (gain * rad ^ dr))
    let tolerance := (2:ℝ)^(-precision)
    0 ≤ η ∧ η ≤ 1 ∧
    jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) * radius) ≤ η - tolerance ∧
    ((Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) L σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree)) ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)) ∧
    ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (t * η * (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)) := by
  have ha : 0 ≤ A := le_trans (by positivity) hA
  obtain ⟨hx,hpair,hf,ht⟩ := physicalEtaScale hg hr hbr hu ha hcost hspace hframeCost
  obtain ⟨hac,hjet⟩ := singleArchBudget row col r f a _ P (t*d+1) (cut+jetDegree) hP hC hL hJ hA
  have hfr := singleFrameBudget row col r U _ P (t*d+1) (cut+jetDegree) hjet hframe hcard hL hj
  exact physicalEtaSite row col r f a place t d P (L := L) U cut jetDegree k₁ hg hr
    (fun e => singleStationMass (t := t) e hwidth size fieldCost) hac ht hfr hx hpair hf hk hp

end
end Q484.HeightGrid
