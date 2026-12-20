import Q484.HeightFull.ColumnSourceCount
import Q484.HeightFull.FrequencyStage
import Q484.HeightFull.OrbitWordMoving
namespace Q484.Height
open Q484.QuantTheta Q484.Crystal
open Q484.CompareFull Q484.OnePlaceFull
open Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Q484.Main
theorem columnFrequency {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {D : ℕ → ℕ}
    {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] {k d : ℕ} (scale : PaperScale M D)
    (hk : 2 ≤ k) (e : Fin d ≃ Col I J) (hdim : 0 < d) (v : Col I J → ℂ)
    (e₁ : ℕ) {c₀ : ℕ} (hc₀ : 0 < c₀) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+1+2 ≤ z) :
    ∀ᶠ i in atTop,
    ∀ [NeZero (M i ^ k)] {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
      [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
      (base : MarkWord I J k) (pool : Finset ℕ) [∀ l : ↥pool, Fact l.val.Prime]
      {q : ℕ} (hq : q ∣ M i^k) (hd : ∀ l : ↥pool, l.val ∣ M i^k)
      (F : Set (MarkWord I J k → ℤ))
      (B : ∀ l : ↥pool, Submodule (ZMod l.val) (MarkWord I J k → ZMod l.val))
      (h : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (B l))
      (σ : (K ≃ₐ[L] K) →* CoordinateAut (Col I J) (M i^k))
      (r y : ℕ) (graph : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S := samplingSubgroup base pool hq hd (fun l => pulledGraph (h l) (graph l))
      S.index = M i → sampledBounds (pureCoordinates k v) (M i) k (M i^k) S →
      ∀ {w : ℕ}, 0 < w → ∀ basis : Module.Basis (Fin w) ℤ (rationalLattice (equationSpace ℚ F)),
        (D i : ℝ) ^ (η + (1+θ) * exponent d k * k * w) * (∏ j, ‖(basis j).val‖) ≤ ((y^r : ℕ) : ℝ) →
      ∀ {ε : ℝ}, Metric.infDist (pureCoordinates k v) (equationSpace ℂ F : Set _) ≤ ε →
        Real.sqrt (Fintype.card (Fin k → Fin d) : ℝ) * ε ≤
          (2 : ℝ) ^ (-2 * ((M i : ℝ) * (D i : ℝ) ^ ((1+θ) * exponent d k))) →
      ModelAt L K k d (M i) ((D i:ℝ)^((1+θ)/2)) e₁ power c₀ E K₀ C₀ u T A C ⊥
        (fun g => orbitGridUnit e (σ g)) (v ∘ e) →
      FrequencyCount base pool hq hd F B h (wordRepresentation k σ) r y graph
        ((D i:ℝ)^(-exponent d k)) := by
  filter_upwards [columnSourceCount ht ht1 scale hk e hdim v e₁ hc₀ z targets data ext flux
    seed power E c K₀ C₀ η hη hz hE hc hzc hC₀ u T A C hT hu huz] with i est
  intro nz L K _ _ _ _ _ _ _ base pool _ q hq hd F B h σ r y graph S hi hs w hw basis hcost ε hdist hε model
  exact orbitWordCount e v F S σ hw basis hcost hdist hε _
    (est (L := L) (K := K) S (fun g => orbitGridUnit e (σ g)) hi hs model)

#print axioms columnFrequency
end Q484.Height
