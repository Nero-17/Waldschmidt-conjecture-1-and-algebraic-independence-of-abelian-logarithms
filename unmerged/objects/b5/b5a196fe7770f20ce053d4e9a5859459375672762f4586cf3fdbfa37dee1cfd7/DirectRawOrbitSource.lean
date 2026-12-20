import Q484.SignedFull.DirectRawWaveRank
import Q484.HeightFull.SingleWaveStream
import Q484.MovingCompare.OrbitPrimaryScale
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true
theorem eventual_raw_orbit_wave {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c C : ℕ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hC : d₀+1 ≤ C+130) {a : ℝ} (ha : 0 < a) :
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
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    (τ : K →ₐ[ℚ] ℂ) (r : ℕ) (B : ℝ) (hB : 1 ≤ B)
    {Ξ : Type} (Z : Ξ → Matrix I I K) {Ω : Type} (single : Ω → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (expand : Fin (n*s) × Bool → Ξ → List Ω),
    let δ := (1/2:ℝ)^(⌈precision 0 m (D₀ i)*smoothR m^((d₀+2:ℕ):ℝ)⌉₊/8)
    let ρ := (Fintype.card I : ℝ) / smoothR m^10
    let X := (RetainedBox full m J × (↥full → Λ)) × W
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
      (Z (encode t l)).map τ.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    (∀ t l, boundedLetter m l →
      (expand t (encode t l)).length ≤ k ∧ Z (encode t l) = ((expand t (encode t l)).map single).prod) →
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L K]
      (ii : L) (bound : ℝ) (degree b₀ : ℕ)
      [Nonempty (sliceData H n N s)] (dataEquiv : Fin b₀ ≃ sliceData H n N s),
    let u := auxU k m
    let rad := smoothR m
    let budget := (m:ℝ)*rad^((C+130:ℕ):ℝ)
    let prec := precision a m (D₀ i)
    τ (algebraMap L K ii) = Complex.I →
    (∀ i j, ‖A i j‖ ≤ bound) → (∀ i j, ‖D i j‖ ≤ bound) →
    bound ≤ 2^((m:ℝ)*rad^d₀) → B+1 ≤ 2^((m:ℝ)*rad^d₀) →
    0 < n*s → Fintype.card I ≤ 2^(u/2) →
    Module.finrank ℚ K ≤ m^degree →
    |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K) →
    ∃ w : RawOrbitWave L u m degree c (k*(k*(3*2^k))) budget rad prec rad single,
      w.τ = τ ∧ w.x = x ∧ w.n = n ∧ w.l = s ∧ w.H = H ∧ w.N₀ = N ∧
      w.r = 2*coordinateRank H n N s x ρ := by
  have hk' : 0 < k := by omega
  filter_upwards [eventualSingleWave scale hk d, eventual_orbit_primary scale hk' hd₀,
    orbit_separate_scale scale hk' C ha,
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 1024),
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop (k*(k*(3*2^k)))),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (((k*(k*(3*2^k)):ℕ):ℝ)*(2*(c:ℝ)))),
    orbit_wave_scale scale hk, eventual_rank_family scale hk' 0 0] with i run hp sep hu hl hR hlenR wave ranks
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
  intro full idx e key v H₀ rest b f A D hda hA U V huv hvu τ r B hB Ξ Z Ω single encode expand δ ρ
  dsimp only
  intro hn hm hi hr hP hsplit hexpand L _ _ _ ii bound degree b₀ _ dataEquiv
  intro hii hA₀ hD₀ hb hB₀ hs hdim hK hdisc
  let u := auxU k m
  let rad := smoothR m
  let E₀ := ⌊(m:ℝ)*rad^d₀⌋₊
  have hr₁ : 1 ≤ rad := hR
  have hH : 0 < H := by
    have hz := hi
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin] at hz
    exact Nat.pos_of_ne_zero (fun hzero => by rw [hzero,zero_mul] at hz; omega)
  obtain ⟨he₀,_,_,hM⟩ := orbit_conditioned e f A D hda hH (show 2 ≤ u from le_trans (by decide : 2 ≤ 1024) hu)
    hdim (by positivity) hb hA₀ hD₀
  obtain ⟨hMW,hPW,hm₀,hP₀,hε⟩ := hp hdim he₀ hB hB₀
  obtain ⟨digits,E,hE,he,hlen⟩ := run W full idx e key v H₀ rest b f A D hda hA U V huv hvu
    τ.toRingHom r B δ hB (by unfold δ; positivity) Z single encode expand _ hε hn hm hi hr hP hsplit hexpand
  obtain ⟨hx,hx',hwave⟩ := wave
  obtain ⟨_,_,hrank,_⟩ := ranks e f hda hH (Nat.pos_of_ne_zero (fun hzero => by rw [hzero,zero_mul] at hs; omega)) hdim
  obtain ⟨hshift,hrd⟩ := raw_wave_rank hr₁ hlenR hx (show 1 ≤ u from le_trans (by decide : 1 ≤ 1024) hu) hdim hrank
  obtain ⟨hW,hR₀,hprec,hle,hscale,_⟩ := sep
  have hw : (m:ℝ)*rad^d₀*rad ≤ (m:ℝ)*rad^((C+130:ℕ):ℝ) := by
    rw [Real.rpow_natCast,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ hC) (Nat.cast_nonneg _)
  refine ⟨{
    H := H, n := n, l := s, N₀ := N, Λ := (↥full → Fin m × Λ), F₀ := F,
    d := b₀, τ := τ, ii := ii, hii := hii, e := e, f := f, A := A, D := D, bound := bound,
    hda := hda, hA := hA₀, hD := hD₀, x := x, digits := digits,
    δ := 1/(2:ℝ)^(gridP u E₀+u+2), ρ := ρ, M := gridM u E₀, P := gridP u E₀,
    r := 2*coordinateRank H n N s x ρ, E := E, hE := hE, he := he, hM := hM,
    hshift := hshift, hrd := hrd, hd := hdim, hu := hu, hm := hm₀, hP := hP₀,
    hx := hx, hx' := hx', dataEquiv := dataEquiv, hδ := by positivity
    hs := hs, hK := hK, hdisc := hdisc, hW := hW, hR := hR₀, hprec := hprec,
    hMW := hMW.trans hw, hPW := hPW.trans hw, hε := le_rfl, hwave := hwave,
    hscale := ?_, hlen := hlen, hlen_u := hl }, rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right hle _) _) (by positivity)).trans hscale

#print axioms eventual_raw_orbit_wave
end Q484.MovingCompare
