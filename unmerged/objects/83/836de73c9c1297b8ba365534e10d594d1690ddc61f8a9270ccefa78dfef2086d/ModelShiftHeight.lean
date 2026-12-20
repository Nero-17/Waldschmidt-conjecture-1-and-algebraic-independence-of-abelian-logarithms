import Q484.SingleCrystal.ChainShiftHeight
import Q484.Tensor.HeightWhole
import Q484.ExtensionsFull.LetterMassWord
import Q484.Upper.PhysicalModel

namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.MovingCompare Q484.Tensor Q484.Upper Q484.ExtensionsFull Q484.Local
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral


theorem physicalOfLetters {K X W Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    (places : Finset (Ideal (𝓞 K))) (letters : Ideal (𝓞 K) → Ξ → Matrix X X (MvPolynomial W K))
    (k d : ℕ) (mass : ℝ) (hmass : 0 ≤ mass)
    (h : ∀ v ∈ places, ∀ q i j, (letters v q i j).totalDegree ≤ d ∧
      ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ (letters v q i j).support, ‖τ ((letters v q i j).coeff e)‖ ≤ mass) :
    PhysicalModel places letters k (k * (3 * 2^k) * d)
      ((1 + (Fintype.card X : ℝ) * mass)^(k * (3 * 2^k))) := by
  refine physicalModel places letters _ _ _ ?_
  intro v hv l hl i j p
  have all (τ : K →ₐ[ℚ] ℂ) := letterMassWord τ.toRingHom (letters v) l (d := d)
    hmass hl (fun q _ a b => ⟨(h v hv q a b).1,(h v hv q a b).2 τ⟩) i j
  exact ⟨(all (Classical.choice inferInstance)).1, fun τ => (all τ).2⟩

set_option maxHeartbeats 2400000 in
theorem wholeHeightOfShift {H m N s : ℕ} [NeZero N] {Y F : Type}
    {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F]
    [Nonempty (sliceData H m N s)]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    {b : ℝ}
    (hda : D * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ b) (hd' : ∀ i k, ‖D i k‖ ≤ b)
    (x : ℝ) (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)

    {Ξ : Type} {count u C₀ len : ℕ} {R : ℝ}
    (hcount : 1 ≤ count) (hR : 4 ≤ R) (huR : (u:ℝ) ≤ R) (hl : (len:ℝ) ≤ R)
    (hcard : Fintype.card I ≤ 2^u)
    (letters : Ξ → Matrix I I K)
    (env : jointEnvelope (fun z => ∃ t i j, letters t i j = z) ((count:ℝ)*R^(C₀+101)*Real.log 2))
    (arch : ∀ (ψ : K →+* ℂ) t i j, ‖ψ (letters t i j)‖ ≤ (2:ℝ)^((count:ℝ)*R^(C₀+101)))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (hlen : ∀ t y, (digits t y).length ≤ len) :
    let Z := fun t j => ((digits t j).map letters).prod
    let W := (count:ℝ)*R^((C₀+130:ℕ):ℝ)
    let B := (2:ℝ)^W
    ∀ {δ ρ : ℝ} {U M P r T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (Z t u i j)‖ ≤ δ)
    (hM : (N : ℝ)^m * b ≤ 2^M)
    (hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T)
    (hrank : ∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m-1)) +
          (waveIndices x).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3),
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ normalizedLogNorm J ≤ W * Real.log 2 ∧
    ∃ u : Fin (m*s) × Bool → ℕ → ℤ,
    ∃ v : Fin (m*s) × Bool → ℕ → K,
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      let tensor := sliceK ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C)
        word out input
      (∀ t k, k ∈ waveIndices x → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t k)) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      WholeHeight bits U M T r v C out input ∧
      Real.sqrt (∑ a, ‖σ (tensor a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) ∧
      ∃ G : Ideal (𝓞 K), G ≠ ⊥ ∧
        normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((m*s : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
        (∀ a, IdealClears G (tensor a)) ∧
        ∀ (τ : K →+* ℂ) a, ‖τ (tensor a)‖ ≤
          (Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s) := by

  intro Z W B δ ρ U M P r T hE he hM hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx'
  obtain ⟨w⟩ := curveShiftHeight (n := m) (l := s) (C := C₀) hcount hR huR hl hcard letters env arch x digits hlen
  obtain ⟨J,hJ,hden,hall,hlog⟩ := w.bounds
  exact ⟨J,hJ,hlog,joint_whole_grid_height σ ii hii bits e f A D hda ha hd' x E Z hE he hM
    hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx' J hJ hden w.nonneg hall⟩

#print axioms physicalOfLetters
#print axioms wholeHeightOfShift
end Q484.SingleCrystal
