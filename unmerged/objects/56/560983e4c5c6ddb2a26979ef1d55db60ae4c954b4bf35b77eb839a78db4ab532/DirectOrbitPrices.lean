import Q484.SignedFull.DirectOrbitRows
import Q484.SignedFull.DirectOrbitLeft
import Q484.SignedFull.DirectOrbitReceive
namespace Q484.HeightGrid.Direct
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

open Q484.Crystal
theorem orbit_endpoint_prices {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ) (o : OrbitStream event u m degree W R precision)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (len : ℕ) {archM : ℝ} (ha : 0 ≤ archM) {M : ℝ} (hM : 0 ≤ M)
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

    (∀ t k (τ : K →+* ℂ), ‖τ (w t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) →
    (∀ t (τ : K →+* ℂ) i k, ‖τ (corr t i k)‖ ≤ (o.r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*u+2*o.M+T+1) + 2 / (2 : ℝ)^bits)) →
    (∀ τ : K →+* ℂ, ∀ i k, ‖τ (out i k)‖ ≤ 2^o.M + 2 / (2 : ℝ)^bits) →
    (∀ τ : K →+* ℂ, ∀ i k, ‖τ (input i k)‖ ≤ 2^o.M + 2 / (2 : ℝ)^bits) →
    let left : Word I J r → Matrix (sliceEndpoint o.H o.n o.N₀ o.l) o.X K :=
      fun b => if b = (fun _ => .scalar) then out else 0
    (∀ (σ : K →ₐ[ℚ] ℂ) t x,
      (∑ k ∈ waveIndices o.x, ‖σ (w t k)‖) + (∑ y, ‖σ (corr t x y)‖) ≤ (2:ℝ)^(20*W)) ∧
    (∀ (σ : K →ₐ[ℚ] ℂ) i, (∑ q, ∑ x, ‖σ (left q i x)‖) ≤ (2:ℝ)^(20*W)*((2:ℝ)^archM)^(len+1)) ∧
    (∀ (σ : K →ₐ[ℚ] ℂ) x k, ‖σ (input x k)‖ ≤ (2:ℝ)^(20*W)*((2:ℝ)^archM)^(len+1)) ∧
    (∀ v letter i j, ‖algebraMap K (receiveField K p place v) (left letter i j)‖ ≤
      (2:ℝ)^(20*W)*((2:ℝ)^M)^(len+1)) ∧
    (∀ v a j, j ∈ waveIndices o.x → ‖algebraMap K (receiveField K p place v) (w a j)‖ ≤ (2:ℝ)^(20*W)) ∧
    (∀ v a i j, ‖algebraMap K (receiveField K p place v) (corr a i j)‖ ≤ (2:ℝ)^(20*W)*((2:ℝ)^M)^(len+1)) ∧
    (∀ v i j, ‖algebraMap K (receiveField K p place v) (input i j)‖ ≤ (2:ℝ)^(20*W)*((2:ℝ)^M)^(len+1)) := by
  intro T bits hw hc ho hi hw' hc' ho' hi' left
  have hx := o.hd.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self u 2))
  have hb : (bits:ℝ) ≤ 10*W := by
    have h₀ := o.hW
    have h₁ := o.hMW
    have h₂ := o.hPW
    have h₃ := Nat.ceil_lt_add_one (show 0 ≤ W by linarith)
    unfold bits T
    push_cast
    linarith
  obtain ⟨h₁,h₂,h₃⟩ := orbitLeft (I:=I) (J:=J) p place r len out input
    o.hMW o.hW hb hx ha hM ho' hi' ho
  obtain ⟨h₄,h₅,h₆,_⟩ := direct_orbit_receive o p place len hM w corr out input hw hc ho hi
  exact ⟨directOrbitRows w corr _ hw' hc' o.hrd hx o.hwave o.hW o.hMW, h₁,h₂,h₃,h₄,h₅,h₆⟩

#print axioms orbit_endpoint_prices
end Q484.HeightGrid.Direct
