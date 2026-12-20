import Q484.HeightGrid.OrbitDirect
import Q484.HeightFull.IntegralGridLift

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

/-- Keep the same algebraic input and output matrices when passing to
the ordered marked words. The clearing ideal belongs to that matrix. -/
open Q484.Crystal
theorem orbit_lift_endpoint {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ) (p : OrbitStream event u m degree W R precision) :
    let T := ⌈W⌉₊+u+1
    let bits := p.P+u+(2*u+2*p.M+T+1)+4
    ∃ j : Fin (p.n*p.l) × Bool → ℕ → ℤ,
      (∀ t k, k ∈ waveIndices p.x → |j t k| ≤ (2 : ℤ)^(waveBit t) * ⌊p.x^3/2⌋₊) ∧
    ∃ c : Fin (p.n*p.l) × Bool → ℕ → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (c t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (c t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ corr : Fin (p.n*p.l) × Bool → Matrix p.X p.X K,
    ∃ out : Matrix (sliceEndpoint p.H p.n p.N₀ p.l) p.X K,
    ∃ input : Matrix p.X (sliceEndpoint p.H p.n p.N₀ p.l) K,
      (∀ t (τ : K →+* ℂ), ((corr t).map τ).rank ≤ p.r) ∧
      (∀ t i k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (corr t i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input i k)) ∧
      (∀ t (τ : K →+* ℂ) i k, ‖τ (corr t i k)‖ ≤ (p.r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*u+2*p.M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ i k, ‖τ (out i k)‖ ≤ 2^p.M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ i k, ‖τ (input i k)‖ ≤ 2^p.M + 2 / (2 : ℝ)^bits) ∧
      ∀ terms : Word I J r → Matrix (sliceEndpoint p.H p.n p.N₀ p.l) p.X K,
      Nonempty (GridInput p.τ
        (sliceK ((fun t => ∑ k ∈ waveIndices p.x, c t k • ((p.digits t (j t k)).map p.Z).prod) + corr)
          word (directionEndpoint r (liftEndpoint r out terms)) input ∘ gridIndex (reverseBitsEquiv (p.n*p.l)) p.dataEquiv) u (W*R)) := by
  intro T bits
  obtain ⟨j,hj,c,hc,hc',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',grid⟩ := orbit_endpoint p
  refine ⟨j,hj,c,hc,hc',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',?_⟩
  intro terms
  rw [direction_liftEndpoint]
  exact grid

#print axioms orbit_lift_endpoint
end Q484.HeightGrid
