import Q484.HeightFull.RankStopScaledResidual
import Q484.HeightFull.StoppedColumnFrequency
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
theorem rankStopStableColumnModel {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {b r₀ : ℕ} {j : ℕ → ℕ}
    {I J : Type} [Finite I] [Finite J] [Fintype (Col I J)] [DecidableEq (Col I J)] {d : ℕ} (scale : PaperScale M (fun t => degree b t (j t)))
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
    ∀ {L : Type} [Field L] [NumberField L] {K : ℕ → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      [∀ i, Algebra L (K i)] [∀ i, IsScalarTower ℚ L (K i)] [∀ i, Fintype (K i ≃ₐ[L] K i)]
      [∀ i, NeZero (M i^k)] (base : MarkWord I J k) (pool : ℕ → Finset ℕ)
      [∀ i, ∀ l : ↥(pool i), Fact l.val.Prime] {p : ℕ} {q : ℕ → ℕ}
      (hq : ∀ i, q i ∣ M i^k) (hd : ∀ i, ∀ l : ↥(pool i), l.val ∣ M i^k)
      (sel : ∀ᶠ i in atTop, M i = sampledIndex (F i) (pool i) (q i) ∧
        ConditionedAt base (pureCoordinates k v) (F i) (pool i) p k (stageSize n (level b n i) (j i)) (q i))
      (σ : ∀ i, (K i ≃ₐ[L] K i) →* CoordinateAut (Col I J) (M i^k))
      (row col : J → I) (a₀ : ℂ),
      let W := fun i (l : ↥(pool i)) => reducedEquationLattice l.val (F i)
      (∀ (B : ∀ i, ∀ l : ↥(pool i), Submodule (ZMod l.val) (MarkWord I J k → ZMod l.val))
        [∀ i, ∀ l : ↥(pool i), Fintype (B i l →ₗ[ZMod l.val] W i l)]
        (h : ∀ i, ∀ l : ↥(pool i), IsCompl (W i l) (B i l)),
        (∀ᶠ i in atTop, ∀ graph : ∀ l : ↥(pool i), B i l →ₗ[ZMod l.val] W i l,
          FrequencyCount base (pool i) (hq i) (hd i) (F i) (B i) (h i) (wordRepresentation k (σ i))
            (count b i (j i)) (window b i (j i)) graph ((D i:ℝ)^(-exponent d k))) →
        RankStopStable row col a₀ r₀ v (cutoff b) j (level b n)) →
      (∀ᶠ i in atTop, ModelAt L (K i) k d (M i) ((D i:ℝ)^((1+θ)/2)) e₁ power c₀ E K₀ C₀ u T A C ⊥
        (fun g => orbitGridUnit e (σ i g)) (v ∘ e)) →
      RankStopStable row col a₀ r₀ v (cutoff b) j (level b n) := by
  intro k n D F L _ _ K _ _ _ _ _ _ base pool _ p q hq hd sel σ row col a₀ W stable models
  choose B h using fun i (l : ↥(pool i)) => (W i l).exists_isCompl
  letI : ∀ i, ∀ l : ↥(pool i), Fintype (B i l →ₗ[ZMod l.val] W i l) := fun i l => by
    letI : NeZero l.val := ⟨(Fact.out : l.val.Prime).ne_zero⟩
    exact Fintype.ofInjective (fun f : B i l →ₗ[ZMod l.val] W i l => (f : B i l → W i l))
      (fun _ _ hfg => LinearMap.ext (congrFun hfg))
  apply stable B h
  filter_upwards [stoppedColumnFrequency ht ht1 scale hr e hdim v e₁ hc₀ z targets data ext flux
    seed power E c K₀ C₀ η hη hz hE hc hzc hC₀ u T A C hT hu huz hv hb hη₁ stop, sel, models] with i est chosen model
  exact est (L := L) (K := K i) base (pool i) (hq i) (hd i) chosen (σ i) model (B i) (h i)

#print axioms rankStopStableColumnModel
end Q484.Height
