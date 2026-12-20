import Q484.HeightFull.ChosenWaveBasis
import Q484.HeightFull.ChosenPricedWave
import Q484.CompareFull.PrincipalRow
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
theorem eventual_jet_sampled_wave {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c C : ℕ) {d₀ : ℕ} (hd₀ : 47 ≤ d₀) (hd : 0 < d) (C₀ A₀ T₀ : ℝ) {c₀ : ℕ} (hc : 0 < c₀) (hA₀' : 0 ≤ A₀) (hT : 49 ≤ T₀) (ht : (d₀:ℝ)+3 ≤ T₀) (hC : d₀+1 ≤ C+130) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    let slots := k*(⌈X m^3⌉₊*d)
    ∀ [NeZero N] [Nonempty β] {K G : Type}
    [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K]
    (M₀ : Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)),
    let U₀ := fun _ : Fin k => M₀
    S.index = m → (∀ [Fintype S], sampledBounds (globalFullTransform U₀ h) m k N S) →
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let σ := P₁ ⊕ (Fin k → β)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod N) ×
      ((Fin k × β) → JetIndex d J₀)) × (Fin slots → Fin N)))
    ∀ (χ : Fin k × β → G → G →* Kˣ) (phase : Fin k × β → G → Fin d → ZMod N)
    (coeff : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K),
    let enum := Equiv.refl (Fin k → Fin d)
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J
    let I := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let right := jetRight χ phase full J J₀ coeff ζ labels m
    ∀ (τ : K →ₐ[ℚ] ℂ) (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hv : ∀ c j, τ (coeff c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hq : ∀ a, Function.Bijective (phase a)) (hχ : ∀ a, Function.Injective (χ a))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    {b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (hdv : ∀ i j, (c₀:K)*coeff i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coeff i j)‖ ≤ b₁)
    (hroot : ζ^N = 1),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb₀ : b₁ ≤ (m:ℝ)^A₀) (hb : (bad:ℝ) ≤ C₀*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hqmul : ∀ r a c, phase r (a*c) = phase r a + phase r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^T₀)))
    , ∀ {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
      [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
      (ii : L) (degree : ℕ),
    let u := auxU k m
    let budget := (m:ℝ)*rad^((C+130:ℕ):ℝ)
    let prec := precision a m (D₀ i)
    τ (algebraMap L K ii) = Complex.I →
    Module.finrank ℚ K ≤ m^degree →
    |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K) →
    let small := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    let len := k*(k*(3*2^k))
    let T := J + full.card*(m-1)
    ∀ {costL archL : ℝ} 
      (env : jointEnvelope (fun z => ∃ a i j, (raw a * corr) i j = z) costL)
      (hleft : ∀ (ψ : K →+* ℂ) a i j, ‖ψ ((raw a * corr) i j)‖ ≤ (2:ℝ)^archL)
      (hU : ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ))),
    costL ≤ small*Real.log 2 → archL ≤ small →
    n ≤ d^k*⌈X m^3⌉₊^k ∧
    ((n*s:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData H n N s)) ≤ (auxU k m:ℝ)/2 ∧
    ∃ o : DirectOrbitWave L u m degree budget rad prec
      (singleLetters box (Subtype labels) (fun _ t => raw t * corr) right),
    o.τ = τ ∧ o.x = x ∧ o.n = n ∧ o.l = s ∧ o.H = H ∧ o.N₀ = N ∧
    (o.r:ℝ) ≤ (2*(gridZ m)⁻¹)*Fintype.card I ∧
    (∀ t z, (o.digits t z).length ≤ len) ∧
    1 ≤ len ∧ len ≤ u ∧ budget*rad ≤ (m:ℝ)*rad^((C+131:ℕ):ℝ) := by
  filter_upwards [eventual_jet_priced_wave scale hk d c C hd₀ hd C₀ A₀ T₀ hc hA₀' hT ht hC ha,
    chosenWaveBasis scale hk hd (by omega : 2 ≤ d₀)] with i recv basis
  intro m N s x β J₀ J slots nz nb K G _ _ _ _ _ M₀ h S U₀ hs hsample P₁ σ full n H
    χ phase coeff ζ raw corr enum labels box I right τ D₁ hv hζ hq hχ hDM B₁ hB' hM hD hB₁ b₁ hb₁
    hdv hall hroot rad bad hb₀ hb hqmul hχmul hleft₀ L _ _ _ _ _ _ _ ii degree u budget prec hii
    hK hdisc small len T costL archL env hleft hU hcost harch
  obtain ⟨hH,hn,hcard,hwidth,hm,⟨row⟩,⟨idx⟩,hpos,hrow,hns,hn₁,ne,size,⟨slotsEq⟩,hbound,
    coord,f,A,D,hda,hA,hA₀,hD₀⟩ := basis S phase M₀ h hsample hs hq
  letI : Nonempty (sliceData H n N s) := ne
  have hh := recv (L:=L) U₀ h S slotsEq coord row idx χ phase coeff ζ raw corr f A D hda hA τ D₁
    hv hζ hq hχ hDM hB' hM hD hB₁ hb₁ hdv hall hroot hn hb₀ hb hqmul hχmul hleft₀ hrow
    rfl hm hpos ii _ degree _ (chosenDataEquiv H n N s) hii hA₀ hD₀ hbound hns hcard hK hdisc
    env hleft hU hcost harch
  dsimp only at hh
  rw [principalRowMap] at hh
  exact ⟨hn₁,size,hh⟩
#print axioms eventual_jet_sampled_wave
end Q484.MovingCompare
