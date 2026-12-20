import Q484.QuantFull.OrbitShiftShiftAt
import Q484.QuantFull.GraphSamples
import Q484.QuantFull.OrbitShiftRawMoving
import Q484.QuantFull.ThetaLocalized
import Q484.CompareFull.RawMoving
import Q484.OneEquation.GraphSamples
namespace Q484.QuantTheta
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
theorem orbitShiftCount {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {D : ℕ → ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {k d : ℕ} (scale : PaperScale M D)
    (hk : 2 ≤ k) (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (e₁ : ℕ) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (u T A C : ℝ) (hT : 49 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z) :
    ∀ᶠ i in atTop,
    ∀ [NeZero (M i ^ k)] {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
      [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
      (S : AddSubgroup ((Fin k → Letter ι) → ZMod (M i^k)))
      (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i^k)))ˣ)
      (hi : S.index = M i) (hs : sampledBounds (sample k τ U v) (M i) k (M i^k) S),
      let S' := S.map (permute (wordEquiv k e) (M i^k)).toAddMonoidHom
      let w := periodVector τ U v ∘ e
      ShiftAt θ L K k d (M i) (D i) e₁ power E K₀ C₀ u T A C S' g w →
      ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
        γ ≠ 1 ∧ Q484.QuantTheta.moving θ (m := M i) S' g w (D i) η γ)).card : ℝ) <
          (D i : ℝ) ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  have count := Q484.QuantTheta.shift_count ht ht1 (M := M) (D := fun i => (D i : ℝ)) (k := k) (d := d) scale.m_top
    (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D hk
    (Fin.pos (e.symm (.inl ()))) e₁ z targets data ext flux seed power E c K₀ C₀
    η hη hz hE hc hzc hC₀ k u T A C hT hu huz
  filter_upwards [count] with i est
  intro nz L K _ _ _ _ _ _ _ S g hi hs S' w shift
  have hbound := permuteSample (wordEquiv k e) (S := S) hs
  have heq : sample k τ U v ∘ wordEquiv k e = (fun x => ∏ r, w (x r)) := rfl
  rw [heq] at hbound
  exact est (L := L) (K := K) S' g w ((S.index_map_equiv (permute (wordEquiv k e) (M i^k))).trans hi)
    hbound shift

#print axioms orbitShiftCount
end Q484.QuantTheta

