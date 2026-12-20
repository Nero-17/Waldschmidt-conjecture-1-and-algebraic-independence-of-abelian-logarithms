import Q484.HeightFull.ColumnFrequency
import Q484.HeightFull.OrbitWordSample
import Q484.HeightFull.OrbitWordScale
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
open Q484.Signed Q484.OneEquation
theorem stoppedColumnFrequency {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {b r₀ : ℕ} {j : ℕ → ℕ}
    {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] {d : ℕ} (scale : PaperScale M (fun t => degree b t (j t)))
    (hr : 0 < r₀) (e : Fin d ≃ Col I J) (hdim : 0 < d) (v : Col I J → ℂ)
    (e₁ : ℕ) {c₀ : ℕ} (hc₀ : 0 < c₀) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(2*r₀+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+1+2 ≤ z)
    (hv : v .scalar ≠ 0) (hb : 0 < b) (hη₁ : η ≤ 1/2)
    (stop : ∀ᶠ t in atTop, markStopped r₀ (Fintype.card (MarkWord I J (2*r₀))) v
      (cutoff b t) (level b (Fintype.card (MarkWord I J (2*r₀))) t) (j t)) :
    let k := 2*r₀
    let n := Fintype.card (MarkWord I J k)
    let D := fun t => degree b t (j t)
    let F := fun t => stageForms (symmetryForms (Col I J) k) (pureCoordinates k v)
      (cutoff b t) (stageError n (level b n t)) (j t)
    ∀ᶠ i in atTop,
    ∀ [NeZero (M i ^ (2*r₀))] {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
      [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
      (base : MarkWord I J k) (pool : Finset ℕ) [∀ l : ↥pool, Fact l.val.Prime]
      {p q : ℕ} (hq : q ∣ M i^k) (hd : ∀ l : ↥pool, l.val ∣ M i^k)
      (sel : M i = sampledIndex (F i) pool q ∧ ConditionedAt base (pureCoordinates k v)
        (F i) pool p k (stageSize n (level b n i) (j i)) q)
      (σ : (K ≃ₐ[L] K) →* CoordinateAut (Col I J) (M i^k)),
      ModelAt L K k d (M i) ((D i:ℝ)^((1+θ)/2)) e₁ power c₀ E K₀ C₀ u T A C ⊥
        (fun g => orbitGridUnit e (σ g)) (v ∘ e) →
      ∀ (B : ∀ l : ↥pool, Submodule (ZMod l.val) (MarkWord I J k → ZMod l.val))
        (h : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val (F i)) (B l))
        (graph : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val (F i)),
      FrequencyCount base pool hq hd (F i) B h (wordRepresentation k σ)
        (count b i (j i)) (window b i (j i)) graph ((D i:ℝ)^(-exponent d k)) := by
  intro k n D F
  have hk : 2 ≤ 2*r₀ := by omega
  filter_upwards [columnFrequency ht ht1 scale hk e hdim v e₁ hc₀ z targets data ext flux
    seed power E c K₀ C₀ η hη hz hE hc hzc hC₀ u T A C hT hu huz,
    orbitWordScale e hr v hv hb stop scale ht1 hη₁] with i est cost
  intro nz L K _ _ _ _ _ _ _ base pool _ p q hq hd sel σ model B h graph
  obtain ⟨hm,hi,hs⟩ := orbitWordSample sel hq hd B h graph
  obtain ⟨w,hw,basis,hcost,ε,hdist,hε⟩ := cost hm
  exact est (L := L) (K := K) base pool hq hd (F i) B h σ
    (count b i (j i)) (window b i (j i)) graph hi hs hw basis hcost hdist hε model

#print axioms stoppedColumnFrequency
end Q484.Height
