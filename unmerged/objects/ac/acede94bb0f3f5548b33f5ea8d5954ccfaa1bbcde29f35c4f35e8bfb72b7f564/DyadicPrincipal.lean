import Q484.CompareFull.PrincipalRound
import Q484.CompareFull.PrincipalScale
import Q484.MovingCompare.OrbitConditioned
import Q484.MovingCompare.WordSize
import Q484.MovingCompare.OrbitRegisterSlice

namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Criterion Q484.Tensor Q484.Quant Q484.ExtensionsFull NumberField
open Q484.MovingCompare Q484.Scales Filter
open scoped NumberField Classical

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem dyadicPrincipal {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
    let U := auxU k (seq i)
    let N := (seq i)^k
    let s := gridS k (seq i)
    let x := gridY (seq i)
    ∀ {H m : ℕ} [NeZero N] {Y F : Type}
    {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    {L : Type} [Field L] [NumberField L] [Algebra L K]
    (σ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1)
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    {W budget : ℝ},
    D * A = 1 → (∀ i j, ‖A i j‖ ≤ (2:ℝ)^W) → (∀ i j, ‖D i j‖ ≤ (2:ℝ)^W) →
    0 ≤ W → 0 < H → 0 < m → Fintype.card I ≤ 2^(U/2) → m*s+1 ≤ U →
    ∀ (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    {Ξ : Type} (letters : Ξ → Matrix I I K)
    (digits : Fin (m*s) × Bool → ℤ → List Ξ),
    let E₀ := ⌊W⌋₊
    let A₀ := ⌈budget⌉₊
    let M := gridM U E₀
    let P := gridP U E₀
    let δ := 1 / (2:ℝ)^(P+U+2)
    let ρ := (Fintype.card I:ℝ) / smoothR (seq i)^10
    let r := coordinateRank H m N s x ρ
    let T := gridT U A₀
    let bits := gridBits U E₀ A₀
    let B := (2:ℝ)^budget
    (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) →
    (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (((digits t u).map letters).prod i j)‖ ≤ δ) →
    WordSize (n := m) (l := s) x letters digits budget B →
    ∃ ii : K, σ ii = Complex.I ∧ Nonempty (sliceData H m N s) ∧
    Nonempty (WordSize (n := m) (l := s) x letters digits budget B) ∧
    (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
    (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (((digits t u).map letters).prod i j)‖ ≤ δ) ∧
    (N:ℝ)^m * (2:ℝ)^W ≤ 2^M ∧
    ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1) ∧
    ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T ∧
    (∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) * (N : ℝ)^(m-1)) +
        (waveIndices x).card * ρ ≤ r) ∧
    r ≤ 2^U ∧ P+U+(2*U+2*M+T+1)+4 ≤ bits ∧
    Fintype.card I ≤ 2^(U/2) ∧ m*s+1 ≤ U ∧
    1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧ (2*U+2*M+1)*U^3 ≤ P ∧
    0 ≤ x ∧ (U:ℝ)^1203 ≤ x^3 ∧
    r ≤ Fintype.card I/(2*U^500) ∧ (r:ℝ) ≤ (Fintype.card I:ℝ) / gridZ (seq i) := by
  filter_upwards [principalScale scale hk, eventual_orbit_register_slice scale hk 1]
    with i hscale hdy
  intro U N s x H m _ Y F K I _ _ _ _ _ _ _ _ L _ _ _ σ imag himag e f A D W budget
    hda ha hd hW hH hn hdim hwidth E Ξ letters digits E₀ A₀ M P δ ρ r T bits B hE he size
  have hB : B ≤ (2:ℝ)^A₀ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  obtain ⟨hsmall,hsize,hrank,hrd,hbits,hu,hm,hp,hx,hx',hr',hrZ⟩ :=
    hscale e f hda hH hn hdim E₀ A₀ hB
  have hu' : 1024 ≤ U := hu
  have hM := (orbit_conditioned e f A D hda hH (by omega : 2 ≤ U)
    hdim hW le_rfl ha hd).2.2.2
  have htest : 2^s ≤ N := hdy.2.1
  letI : Nonempty (sliceData H m N s) := (orbit_register_slice (m := m) hH htest).1
  obtain ⟨_,ii,hii⟩ := singleEmbeddingChoice imag himag σ
  exact ⟨ii,hii,inferInstance,⟨size⟩,hE,he,hM,hsmall,hsize,hrank,hrd,hbits,hdim,hwidth,
    hu,hm,hp,hx,hx',hr',hrZ⟩

#print axioms dyadicPrincipal
end Q484.CompareFull
