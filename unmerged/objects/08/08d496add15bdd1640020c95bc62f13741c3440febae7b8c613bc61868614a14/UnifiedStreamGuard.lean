import Q484.SignedDirection.UnifiedGuardDigits
import Q484.SignedDirection.UnifiedPricedEnum
import Q484.SignedDirection.UnifiedStreamEnum
import Q484.JointCrystal.ManyStreamPrincipal
import Q484.JointCrystal.ManyStreamNorm
import Q484.JointCrystal.ManyStreamError
import Q484.JointCrystal.ManyStreamBig
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
open Q484.SingleCrystal Q484.HeightGrid IsDedekindDomain NumberField
open scoped NumberField
set_option maxHeartbeats 7500000
theorem manyStreamGuardEnum {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c : ℕ) (hd : 0 < d) (C₀ A₀ u T : ℝ) (hu : ((k+71:ℕ):ℝ) ≤ u) (ht : max u 1 + 3 ≤ T) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    let β := Fin ⌈X m^3⌉₊
    let J := jetOrder m
    let J₀ := m*⌈smoothR m⌉₊^(k+65)
    ∀ {H n slots : ℕ} [NeZero N] {F K G : Type}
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
    (hv : ∀ c j, τ (coeff c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hq : ∀ a, Function.Bijective (phase a)) (hχ : ∀ a, Function.Injective (χ a))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    {c₀ : ℕ} {b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (hdv : ∀ i j, (c₀:K)*coeff i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coeff i j)‖ ≤ b₁)
    (hroot : ζ^N = 1) (hpos : 0 < n),
    let rad := smoothR m
    let ε := (2:ℝ)^(-((m:ℝ)*rad^T))
    ∀ {bad : ℕ} (hb₀ : b₁ ≤ (m:ℝ)^A₀) (hb : (bad:ℝ) ≤ C₀*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hqmul : ∀ r a c, phase r (a*c) = phase r a + phase r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε),
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    ∀ (hU : ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)))
      (Wexp : ℝ) (t₀ : Fin (n*s) × Bool),
    0 ≤ Wexp → Wexp ≤ (m:ℝ)*rad^u → Fintype.card I ≤ 2^(auxU k m/2) →
    let tol := 1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)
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
    ∀ {Base L I₁ J₁ Copies Y Block : Type} [Field Base] [NumberField Base]
      [Algebra Base K] [Field L] [Algebra L K] [Algebra L ℂ]
      [Fintype Copies] [DecidableEq Copies] [Fintype Y] [DecidableEq Y]
      [Fintype Block] [DecidableEq Block]
      (place : Ideal (𝓞 Base)) [place.IsMaximal]
      (letters : ↥(primesOverFinset place (𝓞 K)) → SingleAlphabet (Fin k × β) d m →
        Matrix I I (MvPolynomial (MarkParam I₁ J₁) K))
      (Z₀ : SingleAlphabet (Fin k × β) d m → Matrix I I K)
      (hZ : ∀ l, Z₀ l = single l) (degree r₁ : ℕ) (B' b' gap : ℝ),
      let polyL := fun w a => ((expand a).map (letters w)).prod
      let places := primesOverFinset place (𝓞 K)
      let size := (auxU k m)^100*((n*s+2)*(k*(3*2^k)*(k*degree)))+1
      (∀ v ∈ places, ∀ (node : MarkParam I₁ J₁ → Fin size) (φ : K →ₐ[L] ℂ),
        OrbitFiber (m₂ := m) (fun l => (streamLetters places polyL v l).map
          (MvPolynomial.eval (fun i => ((node i).val : K))))
          φ.toRingHom Prod.mk Y Copies Block (auxU k m) r₁ x
          ((2:ℝ)^((m:ℝ)^(10:ℝ))) B' b' gap) →
      GuardBigDigits (L:=L) (k:=k) (precision:=m) place letters Z₀ degree Wexp r₁ B' b' gap
        τ e f A D Block Y Copies := by
  filter_upwards [manyStreamPricedEnum scale hk d c hd C₀ A₀ u T hu ht] with i ready
  intro m N s x β J J₀ H n slots nz F K G _ _ _ _ _ _ _ U₀ h κ _ _ enum S slotsEq
  intro P₁ σ full Λ W coord row idx χ phase coeff ζ raw corr labels box I v H₀ right
  intro f A D hda hA τ D₁ hv hζ hq hχ hDM B₁ hB' hM hD hB₁ c₀ b₁ hb₁ hdv hall hroot hpos
  intro rad ε bad hb₀ hb hqmul hχmul hleft hn₀ hm hi hU Wexp t₀ hw hw' hdim
  intro orb active pick rows e left single expand
  let Z := rawLetters box (Subtype labels) slotsEq pick left right
  intro Base L I₁ J₁ Copies Y Block _ _ _ _ _ _ _ _ _ _ _ _ place _ letters Z₀ hZ degree r₁ B' b' gap
  intro polyL places size fiber
  refine guardBigDigitsOfStream (L:=L) (k:=k) (precision:=m) place letters Z₀ degree Wexp
    r₁ B' b' gap τ e f A D single hZ expand Z ?_ fiber
  exact ready U₀ h enum S slotsEq coord row idx χ phase coeff ζ raw corr f A D hda hA τ D₁
    hv hζ hq hχ hDM hB' hM hD hB₁ hb₁ hdv hall hroot hpos hb₀ hb hqmul hχmul hleft
    hn₀ hm hi hU Wexp t₀ hw hw' hdim
#print axioms manyStreamGuardEnum
end Q484.MovingCompare

