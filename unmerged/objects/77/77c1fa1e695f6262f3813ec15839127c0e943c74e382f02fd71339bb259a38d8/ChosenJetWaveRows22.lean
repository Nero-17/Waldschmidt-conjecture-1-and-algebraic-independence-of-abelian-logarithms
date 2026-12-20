import Q484.SignedFull.JetOrbitDigitsRows22
import Q484.SignedFull.DirectSingleWave
import Q484.SignedFull.SingleWordSizeRows22
import Q484.SignedFull.SingleRankRows22
namespace Q484.CompareFull
open Q484.Smooth Q484.MovingCompare Q484.HeightGrid.Direct Q484.Local NumberField
open scoped Classical NumberField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {k d m slots J : ℕ} {β I G K : Type} [Field K] [NumberField K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))


def single_word_wave_rows22
    (raw : (Fin k × β) × BoundedFrequency d m → Matrix F F K) (U : Matrix F F K)
    (right : UnitSign → Matrix Rows Rows K)
    {costL costR archL archR W : ℝ} {u len level degree c : ℕ} {R₀ radius prec : ℝ}
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (hall : ∀ (σ : K →+* ℂ) a i j, ‖σ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL)
    {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) (hlog : normalizedLogNorm D ≤ costR)
    (hden : ∀ a i j, IdealClears D (right a i j))
    (harch : ∀ (σ : K →+* ℂ) a i j, ‖σ (right a i j)‖ ≤ (2:ℝ)^archR)
    {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
    [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
    (w : RawOrbitWave L u level degree c len W radius prec R₀
      (singleLetters T Y (fun r a => raw (r,a)) right))
    (hr : 0 < R₀)
    (hU : ((1-U).rank:ℝ) * R₀^31 ≤ (Fintype.card F:ℝ) * (2*(c:ℝ)))
    (hcost : (len:ℝ)*(costL+costR) ≤ W*Real.log 2)
    (hw : (len:ℝ)*((u:ℝ)+max (max archL archR) 0+1) ≤ W) :
    DirectOrbitWave L u level degree W radius prec (singleLetters T Y (fun r a => raw (r,a) * U) right) := by
  let Z := singleLetters T Y (fun r a => raw (r,a) * U) right
  have hs := single_word_size_rows22 T Y raw U right env hall hD hlog hden harch w.hd hcost hw
    w.x w.digits w.hlen
  have rank := directSingleRankRows22 T Y raw U right hr.le hU
  exact RawOrbitWave.correctLetters _ Z w hr rank (Classical.choice hs)

#print axioms single_word_wave_rows22
end
end Q484.CompareFull
namespace Q484.CompareFull
open Q484.MovingCompare Q484.Local NumberField
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

set_option backward.isDefEq.respectTransparency true
noncomputable def jet_single_word_wave_rows22 {k d N : ℕ} [NeZero N] {β G K σ : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Fintype σ] [DecidableEq σ]
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset σ) (J J₀ : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] [Fintype (Subtype P)] (m : ℕ) {c₀ : ℕ} {b : ℝ}
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b) (hb : 0 ≤ b) (hc : 0 < c₀)
    (raw : (Fin k × β) × BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {costL archL archR W : ℝ} {u len degree c : ℕ} {R₀ radius prec : ℝ}
    {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
    [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (ha : ∀ (ψ : K →+* ℂ) a i j, ‖ψ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL) :
    let T := J + full.card * (m-1)
    let den := Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial
    let B := RetainedBox full m J
    let right := jetRight χ q full J J₀ v ζ P m
    RawOrbitWave L u m degree c len W radius prec R₀
      (singleLetters B (Subtype P) (fun r a => raw (r,a)) right) →
    0 < R₀ →
    ((1-U).rank:ℝ) * R₀^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ) * (2*(c:ℝ)) →
    (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) * (Fintype.card σ : ℝ) *
      b * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T ≤ (2:ℝ)^archR →
    (len:ℝ)*(costL+Real.log (den:ℝ)) ≤ W*Real.log 2 →
    (len:ℝ)*((u:ℝ)+max (max archL archR) 0+1) ≤ W →
    DirectOrbitWave L u m degree W radius prec (singleLetters B (Subtype P) (fun r a => raw (r,a) * U) right) := by
  intro T den B right w hr hU harch hcost hw
  have hp : 0 < den := by
    unfold den
    exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos (pow_pos hc _)) (Nat.factorial_pos _)
  have h := jetDen χ q full J J₀ v ζ P m hχ hroot hdv hall hb
  exact single_word_wave_rows22 B (Subtype P) raw U right env ha (natCast_span_ne_bot hp)
    (by rw [normalizedLogNorm_natCast]) h.1
    (fun ψ a i j => (h.2 a ψ i j).trans harch) w hr hU hcost hw

#print axioms jet_single_word_wave_rows22
end Q484.CompareFull
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
theorem eventual_jet_direct_wave_rows22 {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c C : ℕ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hC : d₀+1 ≤ C+130) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J : ℕ} [NeZero N] {σ Λ F K κ β G : Type} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (J₀ : ℕ) (χ : Fin k × β → G → G →* Kˣ) (phase : Fin k × β → G → Fin d → ZMod N)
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
    ∀ (e : I ≃ Fin H × (↥full → Fin m × Λ))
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
    ∃ w : RawOrbitWave L u m degree c len budget rad prec rad single,
    ∃ hcost : (len:ℝ)*(costL+Real.log (den:ℝ)) ≤ budget*Real.log 2,
    ∃ hw : (len:ℝ)*((u:ℝ)+max (max archL small) 0+1) ≤ budget,
    let o := jet_single_word_wave_rows22 χ phase full J J₀ coeff ζ labels m hχ hroot hdv hall hb₁ hc
      raw corr env hleft w (smoothR_pos m) hU harch hcost hw
    o.τ = τ ∧ o.x = x ∧ o.n = n ∧ o.l = s ∧ o.H = H ∧ o.N₀ = N ∧
    o.r = 2*coordinateRank H n N s x ρ ∧
    o.digits = w.digits ∧ (∀ t z, (o.digits t z).length ≤ len) ∧
    1 ≤ len ∧ len ≤ u ∧ budget*rad ≤ (m:ℝ)*rad^((C+131:ℕ):ℝ) := by
  filter_upwards [eventual_jet_orbit_stream_rows22 scale hk d c C hd₀ hC ha] with i recv
  intro m N s x H n J nz σ Λ F K κ β G _ _ _ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
  intro full idx J₀ χ phase coeff ζ labels _ _ raw corr box I Ω right single
  intro e key v H₀ rest b f A D hda hA U V huv hvu τ r B hB Ξ Z encode expand δ ρ
  intro e₀ C₀ R q P hn hm hi hr hP hsplit hexpand L _ _ _ _ _ _ _ ii bound degree b₀ _ dataEquiv
  intro u rad budget prec hii hA₀ hD₀ hb hB₀ hs hdim hK hdisc small len T c₀ b₁ costL archL
  intro hχ hroot hdv hall hb₁ hc env hleft hU harch den hcostL hcostR harchL
  obtain ⟨w,hcost,hw,hτ,hx,hn',hs',hH,hN,hrank,hZ⟩ := recv (L:=L) W full idx J₀ χ phase coeff ζ labels raw corr
    e key v H₀ rest b f A D hda hA U V huv hvu τ r B hB Z encode expand hn hm hi hr hP hsplit hexpand
    ii bound degree b₀ dataEquiv hii hA₀ hD₀ hb hB₀ hs hdim hK hdisc hχ hroot hdv hall hb₁ hc env hleft
    hU harch hcostL hcostR harchL
  have hk' : 0 < k := by omega
  have hp : 1 ≤ len := by change 0 < len; unfold len; positivity
  have hwidth : budget*rad ≤ (m:ℝ)*rad^((C+131:ℕ):ℝ) := by
    unfold budget
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_assoc, ← pow_succ]
  exact ⟨w,hcost,hw,hτ,hx,hn',hs',hH,hN,hrank,rfl,w.hlen,hp,w.hlen_u,hwidth⟩
#print axioms eventual_jet_direct_wave_rows22
end Q484.MovingCompare


