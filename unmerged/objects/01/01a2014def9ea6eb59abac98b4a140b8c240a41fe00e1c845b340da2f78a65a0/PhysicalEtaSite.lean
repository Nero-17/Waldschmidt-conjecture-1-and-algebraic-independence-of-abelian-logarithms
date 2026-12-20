import Q484.SignedFull.PhysicalEtaCost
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
theorem physicalEtaSite
    {h m₀ N₂ s₀ : ℕ} {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [DecidablePred (pairedProlongation (F := F) L)]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (cut jetDegree k₁ : ℕ)
    {x a₀ j b gain rad br dr precision : ℝ}
    (hg : 0 < gain) (hr : 2 ≤ rad)
    (hmass : ∀ e : Finset (F →ₐ[ℚ] ℂ), (e.card : ℝ) *
      Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) ≤ (2:ℝ)^x)
    (ha : (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree)) + 1 ≤ (2:ℝ)^a₀)
    (ht : (t:ℝ) ≤ (2:ℝ)^b)
    (hj : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r)) ≤ (2:ℝ)^j)
    (hbase : x + a₀*t ≤ gain * rad ^ (br-1))
    (hpair : x + b + a₀*t ≤ gain * rad ^ dr)
    (hframe : j ≤ gain * rad ^ dr)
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
  intro radius η tolerance
  exact physicalEtaCost hg hr (by positivity) (by positivity)
    (archBudget_nonneg row col r f a _ P _ _) (hmass _) (hmass _) ha ht hj hbase hpair hframe hk hp

end
end Q484.HeightGrid
