import Q484.HeightFull.OrbitGridUnit
import Q484.QuantFull.OrbitShiftCount
import Q484.QuantFull.OrbitSourceShift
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
theorem columnSourceCount {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {D : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {k d : ℕ} (scale : PaperScale M D)
    (hk : 2 ≤ k) (e : Fin d ≃ κ) (hdim : 0 < d) (v : κ → ℂ)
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
      (S : AddSubgroup ((Fin k → κ) → ZMod (M i^k)))
      (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i^k)))ˣ)
      (hi : S.index = M i) (hs : sampledBounds (pureCoordinates k v) (M i) k (M i^k) S),
      let S' := S.map (permute (Equiv.arrowCongr (Equiv.refl (Fin k)) e) (M i^k)).toAddMonoidHom
      let w := v ∘ e
      ModelAt L K k d (M i) ((D i:ℝ)^((1+θ)/2)) e₁ power c₀ E K₀ C₀ u T A C ⊥ g w →
      ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
        γ ≠ 1 ∧ Q484.QuantTheta.moving θ (m := M i) S' g w (D i) η γ)).card : ℝ) <
          (D i : ℝ) ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by

  have count := Q484.QuantTheta.shift_count ht ht1 (M := M) (D := fun i => (D i : ℝ)) (k := k) (d := d) scale.m_top
    (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D hk
    hdim e₁ z targets data ext flux seed power E c K₀ C₀
    η hη hz hE hc hzc hC₀ k (u+1) T A C hT (by linarith) huz
  have shift := orbitSourceShift θ scale hk hdim hc₀ A u hu
  filter_upwards [count,shift] with i est source
  intro nz L K _ _ _ _ _ _ _ S g hi hs S' w model
  let idx := Equiv.arrowCongr (Equiv.refl (Fin k)) e
  have hbound := permuteSample idx (S := S) hs
  have heq : pureCoordinates k v ∘ idx = (fun x => ∏ r, w (x r)) := rfl
  rw [heq] at hbound
  have hindex : S'.index = M i := (S.index_map_equiv (permute idx (M i^k))).trans hi
  apply est (L := L) (K := K) S' g w hindex hbound
  exact source (L := L) (K := K) (D := D i) (S := S') (Nat.cast_nonneg _) hindex model

#print axioms columnSourceCount
end Q484.QuantTheta
