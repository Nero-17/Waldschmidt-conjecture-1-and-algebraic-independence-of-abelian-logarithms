import Q484.Moving25.Principal
import Q484.Moving25.Probe
namespace Q484.CompareFull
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
set_option maxRecDepth 16384


open NumberField
theorem principalMovingChosen25 {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e₁ : ℕ)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (power : ℕ) (K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hC₀ : 0 ≤ C₀) :
    let z : ℝ := 10 * (((2 * (k + 65) : ℕ) : ℝ)) + 41
    let E : ℝ := 2 * (2 * (z + 1) + 1)
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D₁ : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D₁ * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
    (σ₀ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {Wexp budget : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^Wexp)
    (hd : ∀ i j, ‖D₁ i j‖ ≤ (2:ℝ)^Wexp)
    (hW : 0 ≤ Wexp) (hH : 0 < H) (hn : 0 < n)
    (hdim : Fintype.card I ≤ 2^(auxU k m/2)) (hwidth : n*s+1 ≤ auxU k m)
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥) {size : ℝ} (hs : 0 ≤ size)
    (hden : ∀ t l, boundedLetter m l → ∀ i j, IdealClears den (Z (encode t l) i j))
    (hall : ∀ t l, boundedLetter m l → ∀ (τ : K →+* ℂ) i j, ‖τ (Z (encode t l) i j)‖ ≤ size)
    (hsize : ((Fintype.card I : ℝ) * size + 1)^(k * (3 * 2^k)) ≤ (2:ℝ)^budget)
    (hlog : ((k * (3 * 2^k) : ℕ):ℝ) * normalizedLogNorm den ≤ budget * Real.log 2)
    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤
            1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)),
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^waveBit t * ⌊x^3/2⌋₊
    let ρ := (Fintype.card I : ℝ) / smoothR m^10

    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ)/Fintype.card I ≤ (smoothR m^18)⁻¹ →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    Wexp ≤ (m:ℝ) * smoothR m ^ (z-1) → budget ≤ (m:ℝ) * smoothR m ^ (z-1) →
    (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e₁ →
    Q484.Local.complexBallApproximation K →
    ∀ (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
      (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (direction : Fin d → ℂ),
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 → ∀ l a b,
      ‖orbitEmbedding σ₀ γ (Z l a b)‖ ≤ (2:ℝ)^((m:ℝ)*smoothR m^z)) →
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 →
      LocalizedLetters (D i) E none power K₀ C₀ S (g γ) (fun a => ∏ r, direction (a r))
        (orbitEmbedding σ₀ γ).toRingHom I Z H n N s) →
    ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
      γ ≠ 1 ∧ moving (m := M i) S g direction (D i) η γ)).card : ℝ) <
        D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  let c : ℝ := ((2 * (k + 65) : ℕ) : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  exact principalMovingFromATG25 hm hd hr hl hk hdim e₁ (10*c+41)
    extension comparison boundary plane power (2*(2*(10*c+41+1)+1)) c K₀ C₀
    η hη (by linarith) le_rfl le_rfl (by linarith) hC₀

#print axioms principalMovingChosen25
end Q484.CompareFull
