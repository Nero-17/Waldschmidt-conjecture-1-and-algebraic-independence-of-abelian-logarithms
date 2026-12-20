import Q484.SignedFull.ChosenPhaseWaveRows22
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
theorem eventual_jet_installed_wave_rows22 {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c C : ℕ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hC : d₀+1 ≤ C+130) {a : ℝ} (ha : 0 < a) :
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
    ∀ (coord : Fin n ≃ ↥full × (Fin k → Fin d)) 
    (row : ((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀ × G)) × JetIndex (fullᶜ).card J ≃ Fin H)
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (χ : Fin k × β → G → G →* Kˣ) (phase : Fin k × β → G → Fin d → ZMod N)
    (coeff : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (raw : (Fin k × β) × BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K),
    let enum := Equiv.refl (Fin k → Fin d)
    let labels := allowedLabels β (↑(S.map (targetEquiv N enum).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J
    let I := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let v := globalLabelValue S coord
    let H₀ := globalDirectionValue U₀ h enum coord
    let right := jetRight χ phase full J J₀ coeff ζ labels m
    ∀ (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (τ : K →ₐ[ℚ] ℂ) (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hd : 0 < d)
    (hv : ∀ c j, τ (coeff c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hq : ∀ a, Function.Bijective (phase a)) (hχ : ∀ a, Function.Injective (χ a))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ H₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hH : 0 ≤ H₁)
    (hr : 1 + d * (B₁ * (N + (N : ℝ) * J₀)) ≤ Real.exp H₁)
    (hJ : 0 < J₀)
    {c₀ : ℕ} {b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (hdv : ∀ i j, (c₀:K)*coeff i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coeff i j)‖ ≤ b₁)
    (hroot : ζ^N = 1) (hpos : 0 < n),
    let rad := smoothR m
    let δ := (1/2:ℝ)^(⌈precision 0 m (D₀ i)*smoothR m^((d₀+2:ℕ):ℝ)⌉₊/8)
    let dim := (Fintype.card (box × Subtype labels × (Fin k × β → JetIndex d J₀ × G)):ℝ)
    ∀ {B₀ ε C₀ : ℝ} {bad : ℕ} (hx : 8 ≤ rad)
    (hc₀ : 2^22*C₀ ≤ rad) (hb : (bad:ℝ) ≤ C₀*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hn : Fintype.card (Fin k × β) ≤ ⌈rad⌉₊^2)
    (hedge : (2 * ⌈rad⌉₊^19) * (k*m) ≤ N)
    (hB : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (Fin k × β):ℝ) * ε * (B₀+ε)^(Fintype.card (Fin k × β)-1) ≤ δ)
    (hqmul : ∀ r a c, phase r (a*c) = phase r a + phase r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hbig : 4*⌈rad⌉₊^19*Fintype.card (Fin k × β)*d*(J + full.card*(m-1)) ≤ J₀)
    {z : ℝ} (hz₁ : 1 ≤ z)
    (hcost : ∀ f : ℕ, f ≤ (J₀^d*N^d)^Fintype.card (Fin k × β) →
      (f:ℝ)*(Real.exp ((J₀:ℝ)*H₁)^Fintype.card (Fin k × β) * simplexLoss d J₀ B₁^Fintype.card (Fin k × β)) ≤ z)
    (hmask : let T := J+full.card*(m-1)
      (T:ℝ)*(1+(Fintype.card σ :ℝ)*
        (Fintype.card (↥(allSelections (Fin k) (β × Fin d)))*(Real.exp H₁)^Fintype.card (Fin k × β)*b₁))^T ≤ z)
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw (r,u)).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε)
    (hshift : ∀ (t : Fin (n*s) × Bool) (w : Fin k → ℤ), (∀ a, (w a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ.toRingHom J₀ χ phase hq (fun a => U₀ a.1) slotsEq
        (activeShift (activeEmbedding slotsEq (targetGridKey enum coord (gridActive t))) w)
      ∀ a i j, ‖Z₀ a i j‖ ≤ B₀),
    let B := max z (dim*((dim*(z*z))*z))
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
      [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
      (ii : L) (bound : ℝ) (degree b₀ : ℕ)
      [Nonempty (sliceData H n N s)] (dataEquiv : Fin b₀ ≃ sliceData H n N s),
    let u := auxU k m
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
    ∀ {costL archL : ℝ} (hc : 0 < c₀)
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
  filter_upwards [eventual_jet_phase_wave_rows22 scale hk d c C hd₀ hC ha] with i recv
  intro m N s x H n J J₀ slots nz F K β G _ _ _ _ _ _ _ _ _ U₀ h S slotsEq
  intro P₁ σ full Λ W coord row idx χ phase coeff ζ raw corr enum labels box I v H₀ right
  intro f A D hda hA τ D₁ hd hv hζ hq hχ hDM B₁ H₁ hB' hM hD hH hr hJ c₀ b₁ hb₁ hdv hall hroot hpos
  intro rad δ dim B₀ ε C₀ bad hx hc₀ hb hn hedge hB hε hδ hqmul hχmul hbig z hz₁ hcost hmask hleft₀ hshift
  intro B hn₀ hm hi L _ _ _ _ _ _ _ ii bound degree b₀ _ dataEquiv
  intro u budget prec hii hA₀ hD₀ hb₀ hB₀ hs hdim hK hdisc small len T costL archL hc env hleft hU harch
  let orb := orbitEquiv full m J Λ
  let active : Fin (n*s) × Bool → Fin n := gridActive
  let pick := fun t => targetGridKey enum coord (active t)
  let rows := multiJointRows box (Fin k × β) G d J₀
  let e := ((Equiv.refl (Subtype labels)).prodCongr rows).trans
    (globalPassiveRow (targetGridLabels enum S β) orb row)
  let left := fun (r : Fin k × β) (u : BoundedFrequency d m) => raw (r,u)
  let Z := rawLetters box (Subtype labels) slotsEq pick left right
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨⟨huv,hvu⟩,hP,⟨r,hrank,hsplit⟩,hexpand⟩ :=
    principalInstall U₀ h enum S coord slotsEq τ.toRingHom hd m J J₀ coeff hv ζ hζ phase hq χ hχ D₁ hDM
      hB' hM hD hH hr hJ orb row idx hb₁ hdv hall hroot hpos hx hc₀ hb hn (by omega) hedge hB hε
      hδ hqmul hχmul hδ₀ hbig hz₁ hcost hmask active left hleft₀ hshift
  exact recv (L:=L) U₀ h S slotsEq coord idx χ phase coeff ζ labels raw corr e f A D hda hA
    _ _ huv hvu τ r B (hz₁.trans (le_max_left _ _)) Z Prod.mk (rawExpansion slotsEq pick)
    hn₀ hm hi hrank hP hsplit hexpand ii bound degree b₀ dataEquiv hii hA₀ hD₀ hb₀ hB₀ hs hdim
    hK hdisc hχ hroot hdv hall hb₁ hc env hleft hU harch
#print axioms eventual_jet_installed_wave_rows22
end Q484.MovingCompare


