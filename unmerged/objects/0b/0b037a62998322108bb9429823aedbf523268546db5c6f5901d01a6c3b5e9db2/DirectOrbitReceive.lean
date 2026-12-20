import Q484.HeightFull.IntegralGridOrbit
import Q484.HeightFull.ChosenOrbitPrecision
namespace Q484.HeightGrid
open Real Q484.MovingCompare Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant
open Q484.Readout Q484.Smooth Q484.Compression NumberField
open scoped NumberField Classical

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)] {event : (K ≃ₐ[F] K) → Prop}
    {u m degree : ℕ} {W R precision : ℝ}


open Q484.Division IsDedekindDomain Q484.Signed.Direct

theorem direct_orbit_receive (o : OrbitStream event u m degree W R precision)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (len : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (w : Fin (o.n*o.l) × Bool → ℕ → K)
    (corr : Fin (o.n*o.l) × Bool → Matrix o.X o.X K)
    (out : Matrix (sliceEndpoint o.H o.n o.N₀ o.l) o.X K)
    (input : Matrix o.X (sliceEndpoint o.H o.n o.N₀ o.l) K) :
    let T := ⌈W⌉₊+u+1
    let bits := o.P+u+(2*u+2*o.M+T+1)+4
    (∀ a j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (w a j)) →
    (∀ a i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (corr a i j)) →
    (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out i j)) →
    (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input i j)) →
    (∀ v a j, j ∈ waveIndices o.x → ‖algebraMap K (receiveField K p place v) (w a j)‖ ≤ (2:ℝ)^(20*W)) ∧
    (∀ v a i j, ‖algebraMap K (receiveField K p place v) (corr a i j)‖ ≤ (2:ℝ)^(20*W)*((2:ℝ)^M)^(len+1)) ∧
    (∀ v i j, ‖algebraMap K (receiveField K p place v) (input i j)‖ ≤ (2:ℝ)^(20*W)*((2:ℝ)^M)^(len+1)) ∧
    (∀ v i j, ‖algebraMap K (receiveField K p place v) (out i j)‖ ≤ (2:ℝ)^(20*W)*((2:ℝ)^M)^(len+1)) := by
  intro T bits hw hc ho hi
  have hW : 0 ≤ W := (show 0 ≤ (u:ℝ)+2 by positivity).trans o.hW
  have h := chosen_orbit_precision p u o.P o.M len 0 0 W 0
    (20*W+M*((len:ℝ)+1)) 0 M o.hW o.hMW o.hPW hM le_rfl (by positivity) (by positivity)
    (by simp only [Nat.cast_zero,zero_add]; linarith [show 0 ≤ M*((len:ℝ)+1) by positivity])
  exact chosen_rational_local p place (waveIndices o.x) w corr input out hw hc hi ho h.2.1 h.2.2.1

#print axioms direct_orbit_receive
end Q484.HeightGrid
