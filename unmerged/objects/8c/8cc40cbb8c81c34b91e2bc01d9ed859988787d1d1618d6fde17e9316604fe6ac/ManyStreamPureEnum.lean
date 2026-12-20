import Q484.SignedDirection.UnifiedPricedEnum
import Q484.JointCrystal.ManyDirectionScalar
import Q484.MixedFull.CharacterFrequency
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
open Q484.JointCrystal Q484.Mixed Q484.General
theorem manyStreamPureEnum {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c : ℕ) (hd : 0 < d) (C₀ A₀ u T : ℝ) (hu : ((k+71:ℕ):ℝ) ≤ u) (ht : max u 1 + 3 ≤ T) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    let β := Fin ⌈X m^3⌉₊
    let J := jetOrder m
    let J₀ := m*⌈smoothR m⌉₊^(k+65)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ {H n slots : ℕ} [NeZero N] {F K ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ) (basis : Fin d ≃ Q484.CrystalFull.Letter ι)
    (S : AddSubgroup ((Fin k → Q484.CrystalFull.Letter ι) → ZMod N)) (slotsEq : Fin slots ≃ Fin k × β × Fin d),
    let h := pureCoordinates k (manyDirection ι ℂ ∘ basis)
    let coeff := movingDirection β (pureCoordinates k (manyDirection ι K ∘ basis))
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)

    let full := collapsedFull P₁ (Fin k → β)
    let Λ := Multiplicative S
    let W := (P₁ → ZMod N) × ((Fin k × β → JetIndex d J₀) × (Fin (slots-k) → Fin N))
    ∀ (coord : Fin n ≃ ↥full × (Fin k → Q484.CrystalFull.Letter ι)) 
    (row : ((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀ × G)) × JetIndex (fullᶜ).card J ≃ Fin H)
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (χ₀ : G → G →* Kˣ) (ζ : K)
    (hval : ∀ a y, (χ₀ a y : K) = ζ ^ (∑ i, a.toAdd i * y.toAdd i).val)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K),
    let χ := fun _ : Fin k × β => χ₀
    let phase := fun _ : Fin k × β => fun a : G => a.toAdd
    let hq : ∀ j, Function.Bijective (phase j) := divisionQ_bijective
    let enum := Equiv.arrowCongr (Equiv.refl (Fin k)) basis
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
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    (hroot : ζ^N = 1) (hpos : 0 < n),
    let rad := smoothR m
    let ε := (2:ℝ)^(-((m:ℝ)*rad^T))
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ C₀*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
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
    ManyStreamDigitResult (m:=m) (s:=s) (k:=k) x tol τ e f A D Z single expand := by
  filter_upwards [manyStreamPricedEnum scale hk d c hd C₀ A₀ u T hu ht] with i main
  intro m N s x β J J₀ G H n slots nz F K ι _ _ _ _ _ _ U₀ basis S slotsEq h coeff
  intro P₁ full Λ W coord row idx χ₀ ζ hval raw corr χ phase hq enum labels box I v H₀ right
  intro f A D hda hA τ D₁ hζ hDM B₁ hB' hM hD hB₁ hroot hpos rad ε bad hb hleft
  obtain ⟨hv,hdv,hall⟩ := manyDirectionScalar (K:=K) (k:=k) β basis
  obtain ⟨ψ,inj,mul,ev⟩ := divisionCharacter d τ.toRingHom ζ hζ hroot
  have heq : ψ = χ₀ := by
    funext a
    apply MonoidHom.ext
    intro y
    exact Units.ext ((ev a y).trans (hval a y).symm)
  subst ψ
  exact main U₀ h enum S slotsEq coord row idx χ phase coeff ζ raw corr f A D hda hA τ D₁
    (hv τ.toRingHom) hζ hq (fun _ => inj) hDM hB' hM hD hB₁ (c₀:=1) (b₁:=1)
    zero_le_one hdv hall hroot hpos (hB'.trans hB₁) hb divisionQ_mul (fun _ => mul) hleft

#print axioms manyStreamPureEnum
end Q484.MovingCompare


