import Q484.JointCrystal.ManyStreamPrincipal
import Q484.JointCrystal.ManyStreamInstall
import Q484.CompareFull.PrincipalDigits
import Q484.HeightFull.ChosenPhaseWave
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
private theorem manyStreamProdEqEnum {R K : Type} [Field K] [Fintype R]
    (l : List (Matrix R R K)) {a b : DecidableEq R} :
    @List.prod (Matrix R R K) _ (@Matrix.one R K a _ _) l =
    @List.prod (Matrix R R K) _ (@Matrix.one R K b _ _) l := by
  rw [Subsingleton.elim a b]
theorem manyStreamPrincipalEnum {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c : ℕ) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J J₀ slots : ℕ} [NeZero N] {F K β G : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    {κ : Type} [Fintype κ] [DecidableEq κ] (enum : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (slotsEq : Fin slots ≃ Fin k × β × Fin d),
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let σ := P₁ ⊕ (Fin k → β)
    let full := collapsedFull P₁ (Fin k → β)
    let Λ := Multiplicative S
    let W := (P₁ → ZMod N) × ((Fin k × β → JetIndex d J₀) × (Fin (slots-k) → Fin N))
    ∀ (coord : Fin n ≃ ↥full × κ) 
    (row : ((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀ × G)) × JetIndex (fullᶜ).card J ≃ Fin H)
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (χ : Fin k × β → G → G →* Kˣ) (phase : Fin k × β → G → Fin d → ZMod N)
    (coeff : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K),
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
    ∀ (δ : ℝ) (hδ₀ : 0 ≤ δ),
    let dim := (Fintype.card (box × Subtype labels × (Fin k × β → JetIndex d J₀ × G)):ℝ)
    ∀ {B₀ ε C₀ : ℝ} {bad : ℕ} (hx : 8 ≤ rad)
    (hc₀ : 2^22*(C₀+2*(c:ℝ)) ≤ rad) (hb : (bad:ℝ) ≤ C₀*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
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
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε)
    (hshift : ∀ (t : Fin (n*s) × Bool) (w : Fin k → ℤ), (∀ a, (w a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ.toRingHom J₀ χ phase hq (fun a => U₀ a.1) slotsEq
        (activeShift (activeEmbedding slotsEq (targetGridKey enum coord (gridActive t))) w)
      ∀ a i j, ‖Z₀ a i j‖ ≤ B₀),
    let B := max z (dim*((dim*(z*z))*z))
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    ∀ (hU : ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)))
      (Wexp : ℝ) (t₀ : Fin (n*s) × Bool),
    let tol := 1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)
    (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤ tol →
    let orb := orbitEquiv full m J Λ
    let active : Fin (n*s) × Bool → Fin n := gridActive
    let pick := fun t => targetGridKey enum coord (active t)
    let rows := multiJointRows box (Fin k × β) G d J₀
    let e := ((Equiv.refl (Subtype labels)).prodCongr rows).trans
      (globalPassiveRow (targetGridLabels enum S β) orb row)
    let left := fun _ : Fin k × β => fun u => raw u * corr
    let Z := rawLetters box (Subtype labels) slotsEq pick left right
    let single := singleLetters box (Subtype labels) left right
    let expand := rawExpansion (m:=m) slotsEq pick t₀
    ManyStreamDigitResult (m:=m) (s:=s) (k:=k) x tol τ e f A D Z single expand := by
  filter_upwards [principalDigits scale hk d] with i dig
  intro m N s x H n J J₀ slots nz F K β G _ _ _ _ _ _ _ _ _ U₀ h κ _ _ enum S slotsEq
  intro P₁ σ full Λ W coord row idx χ phase coeff ζ raw corr labels box I v H₀ right
  intro f A D hda hA τ D₁ hd hv hζ hq hχ hDM B₁ H₁ hB' hM hD hH hr hJ c₀ b₁ hb₁ hdv hall hroot hpos
  intro rad δ hδ₀ dim B₀ ε C₀ bad hx hc₀ hb hn hedge hB hε hδ hqmul hχmul hbig z hz₁ hcost hmask hleft₀ hshift
  intro B hn₀ hm hi hU Wexp t₀ tol htol orb active pick rows e left Z single expand
  unfold ManyStreamDigitResult
  intro window
  have hex := manyStreamAlphabet box (Subtype labels) slotsEq pick left right (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk) t₀
  refine And.intro (fun w => (hex w).1) ?_
  refine And.intro ?_ ?_
  · intro w
    have hw := (hex w).2
    refine hw.trans ?_
    exact manyStreamProdEqEnum _
  obtain ⟨⟨huv,hvu⟩,hP,⟨r,hrank,hsplit⟩,hexpand⟩ :=
    manyStreamInstall U₀ h enum S coord slotsEq τ.toRingHom hd m J J₀ coeff hv ζ hζ phase hq χ hχ D₁ hDM
      hB' hM hD hH hr hJ orb row idx hb₁ hdv hall hroot hpos hx hc₀ hb hn (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk) hedge hB hε
      hδ hqmul hχmul hδ₀ hbig hz₁ hcost hmask active raw corr hU hleft₀ hshift
  exact dig W full idx e (targetGridEmbedding enum coord) v H₀ (fun _ => globalBothRest U₀ h S)
    (fun t => uniformGridOffset enum coord slotsEq (active t) J₀)
    f A D hda hA _ _ huv hvu τ.toRingHom r B δ (hz₁.trans (le_max_left _ _)) hδ₀
    Z Prod.mk tol htol hn₀ hm hi hrank hP hsplit
#print axioms manyStreamPrincipalEnum
end Q484.MovingCompare
