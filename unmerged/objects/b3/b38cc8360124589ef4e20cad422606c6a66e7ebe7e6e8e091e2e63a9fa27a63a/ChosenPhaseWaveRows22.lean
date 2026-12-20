import Q484.SignedFull.ChosenRankedWaveRows22
import Q484.CompareFull.PrincipalInstall
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
theorem eventual_jet_phase_wave_rows22 {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c C : ℕ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hC : d₀+1 ≤ C+130) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J J₀ slots : ℕ} [NeZero N] {F K β G : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (slotsEq : Fin slots ≃ Fin k × β × Fin d),
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let σ := P₁ ⊕ (Fin k → β)
    let full := collapsedFull P₁ (Fin k → β)
    let Λ := Multiplicative S
    let W := (P₁ → ZMod N) × ((Fin k × β → JetIndex d J₀) × (Fin (slots-k) → Fin N))
    ∀ (coord : Fin n ≃ ↥full × (Fin k → Fin d)) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (χ : Fin k × β → G → G →* Kˣ) (phase : Fin k × β → G → Fin d → ZMod N)
    (coeff : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (labels : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype labels)] [Fintype (Subtype labels)]
    (raw : (Fin k × β) × BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K),
    let box := RetainedBox full m J
    let I := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let Ω := SingleAlphabet (Fin k × β) d m
    let right := jetRight χ phase full J J₀ coeff ζ labels m
    let single := singleLetters box (Subtype labels) (fun r t => raw (r,t)) right
    let enum := Equiv.refl (Fin k → Fin d)
    let key := targetGridEmbedding enum coord
    let v := globalLabelValue S coord
    let H₀ := globalDirectionValue U₀ h enum coord
    let rest := fun _ : Fin (n*s) × Bool => globalBothRest U₀ h S
    let b := fun t : Fin (n*s) × Bool => uniformGridOffset enum coord slotsEq (gridActive t) J₀
    ∀ (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    (τ : K →ₐ[ℚ] ℂ) (r : ℕ) (B : ℝ) (hB : 1 ≤ B)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (expand : Fin (n*s) × Bool → Ξ → List Ω),
    let δ := (1/2:ℝ)^(⌈precision 0 m (D₀ i)*smoothR m^((d₀+2:ℕ):ℝ)⌉₊/8)
    let ρ := (Fintype.card I : ℝ) / smoothR m^10
    let X := (RetainedBox full m J × (↥full → Λ)) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C₀ := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C₀ t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ)/Fintype.card I ≤ (smoothR m^18)⁻¹ →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map τ.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    (∀ t l, boundedLetter m l →
      (expand t (encode t l)).length ≤ k ∧ Z (encode t l) = ((expand t (encode t l)).map single).prod) →
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
      [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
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
    let small := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    let len := k*(k*(3*2^k))
    let T := J + full.card*(m-1)
    ∀ {c₀ : ℕ} {b₁ costL archL : ℝ}
      (hχ : ∀ t, Function.Injective (χ t)) (hroot : ζ^N = 1)
      (hdv : ∀ i j, (c₀:K)*coeff i j ∈ (integralClosure ℤ K).toSubring)
      (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coeff i j)‖ ≤ b₁) (hb₁ : 0 ≤ b₁) (hc : 0 < c₀)
      (env : jointEnvelope (fun z => ∃ a i j, (raw a * corr) i j = z) costL)
      (hleft : ∀ (ψ : K →+* ℂ) a i j, ‖ψ ((raw a * corr) i j)‖ ≤ (2:ℝ)^archL)
      (hU : ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)))
      (harch : (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) * (Fintype.card σ : ℝ) *
        b₁ * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T ≤ (2:ℝ)^small),
    let den := Fintype.card (Fin k × β → G)*c₀^T*T.factorial
    costL ≤ small*Real.log 2 → Real.log (den:ℝ) ≤ small*Real.log 2 → archL ≤ small →
    ∃ o : DirectOrbitWave L u m degree budget rad prec
      (singleLetters box (Subtype labels) (fun r t => raw (r,t) * corr) right),
    o.τ = τ ∧ o.x = x ∧ o.n = n ∧ o.l = s ∧ o.H = H ∧ o.N₀ = N ∧
    (o.r:ℝ) ≤ (2*(gridZ m)⁻¹)*Fintype.card I ∧
    (∀ t z, (o.digits t z).length ≤ len) ∧
    1 ≤ len ∧ len ≤ u ∧ budget*rad ≤ (m:ℝ)*rad^((C+131:ℕ):ℝ) := by
  filter_upwards [eventual_jet_ranked_wave_rows22 scale hk d c C hd₀ hC ha] with i recv
  intro m N s x H n J J₀ slots nz F K β G _ _ _ _ _ _ _ _ _ U₀ h S slotsEq
  intro P₁ σ full Λ W coord idx χ phase coeff ζ labels _ _ raw corr box I Ω right single
  intro enum key v H₀ rest b e f A D hda hA U V huv hvu τ r B hB Ξ Z encode expand
  exact recv (κ := Option (β × Fin d)) W full idx J₀ χ phase coeff ζ labels raw corr
    e key v H₀ rest b f A D hda hA U V huv hvu τ r B hB Z encode expand
#print axioms eventual_jet_phase_wave_rows22
end Q484.MovingCompare


