import Q484.SignedFull.ChosenInstalledWaveRows22
import Q484.HeightFull.ChosenInstallPrice
import Q484.SignedFull.DirectJetRightBudget
import Q484.CompareFull.PrincipalTransport
import Q484.HeightFull.ChosenRawEpsilon
import Q484.CompareFull.InstallBudget
import Q484.CompareFull.PrincipalNorm
import Q484.CompareFull.InstallDimension
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
theorem eventual_jet_priced_wave_rows22 {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c C : ℕ) {d₀ : ℕ} (hd₀ : 47 ≤ d₀) (hd : 0 < d) (C₀ A₀ T₀ : ℝ) {c₀ : ℕ} (hc : 0 < c₀) (hA₀' : 0 ≤ A₀) (hT : 49 ≤ T₀) (ht : (d₀:ℝ)+3 ≤ T₀) (hC : d₀+1 ≤ C+130) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    ∀ {H n slots : ℕ} [NeZero N] [Nonempty β] {F K G : Type}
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
    (hv : ∀ c j, τ (coeff c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hq : ∀ a, Function.Bijective (phase a)) (hχ : ∀ a, Function.Injective (χ a))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    {b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (hdv : ∀ i j, (c₀:K)*coeff i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coeff i j)‖ ≤ b₁)
    (hroot : ζ^N = 1) (hpos : 0 < n),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb₀ : b₁ ≤ (m:ℝ)^A₀) (hb : (bad:ℝ) ≤ C₀*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hqmul : ∀ r a c, phase r (a*c) = phase r a + phase r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw (r,u)).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^T₀)))
    (hdimeq : Fintype.card (box × Subtype labels × (Fin k × β → JetIndex d J₀ × G)) = Fintype.card I),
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
    bound ≤ 2^((m:ℝ)*rad^d₀) → 
    0 < n*s → Fintype.card I ≤ 2^(u/2) →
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
    ∃ o : DirectOrbitWave L u m degree budget rad prec
      (singleLetters box (Subtype labels) (fun r t => raw (r,t) * corr) right),
    o.τ = τ ∧ o.x = x ∧ o.n = n ∧ o.l = s ∧ o.H = H ∧ o.N₀ = N ∧
    (o.r:ℝ) ≤ (2*(gridZ m)⁻¹)*Fintype.card I ∧
    (∀ t z, (o.digits t z).length ≤ len) ∧
    1 ≤ len ∧ len ≤ u ∧ budget*rad ≤ (m:ℝ)*rad^((C+131:ℕ):ℝ) := by
  have hk' : 0 < k := by omega
  filter_upwards [eventual_jet_installed_wave_rows22 scale hk d c C (show 1 ≤ d₀ by omega) hC ha,
    chosenInstallPrice scale hk hd hd₀ A₀ C₀ hA₀', jetRightBudget scale hk hd hc C A₀,
    principalInstallBudget scale hk hd C₀, principalNorm scale hk' d A₀, principalBig scale k d] with i recv price rightBud bud norms big
  intro m N s x β J₀ J H n slots nz nb F K G _ _ _ _ _ _ _ U₀ h S slotsEq
  intro P₁ σ full Λ W coord row idx χ phase coeff ζ raw corr enum labels box I v H₀ right
  intro f A D hda hA τ D₁ hv hζ hq hχ hDM B₁ hB' hM hD hB₁ b₁ hb₁ hdv hall hroot hpos
  intro rad bad hb₀ hb hqmul hχmul hleft₀ hdimeq hn₀ hm hi L _ _ _ _ _ _ _ ii bound degree b₀ _ dataEquiv
  intro u budget prec hii hA₀ hD₀ hbound hs hdim hK hdisc
  obtain ⟨hx,hc',hn',hedge,_,hm',hmax,_,_⟩ := bud
  obtain ⟨hH,hz₁,hJ,hr,hshift,hshiftExp,hcost,hmask,hcost'⟩ := norms hB' hB₁ hb₁ hb₀
  have hdim' := hmax _ hdim
  rw [← hdimeq] at hdim'
  have upper := price.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (hdimeq.le.trans hdim)
  obtain ⟨harch,hden⟩ := rightBud phase hq hb₁ hb₀
  intro small len costL archL env hleft hU hcostL harchL
  have eps := chosenRawEpsilon m (D₀ i) d₀ _ T₀ hm' hx hn' hT ht
  exact recv (L:=L) U₀ h S slotsEq coord row idx χ phase coeff ζ raw corr f A D hda hA τ D₁ hd hv hζ hq hχ
    hDM hB' hM hD hH hr hJ hb₁ hdv hall hroot hpos hx hc' hb hn' hedge (zero_le_one.trans hz₁)
    (show 0 ≤ (2:ℝ)^(-((m:ℝ)*rad^T₀)) by positivity) eps hqmul hχmul big hz₁ hcost hmask hleft₀
    (fun t w hw => principalShiftNorm τ.toRingHom J₀ χ phase hq (fun a => U₀ a.1) slotsEq
      (activeEmbedding slotsEq (targetGridKey enum coord (gridActive t))) w hw (fun a => hM a.1) hB' hH hshift hshiftExp)
    hn₀ hm hi ii bound degree b₀ dataEquiv hii hA₀ hD₀ hbound upper hs hdim hK hdisc hc env hleft hU harch hcostL hden harchL
#print axioms eventual_jet_priced_wave_rows22
end Q484.MovingCompare


