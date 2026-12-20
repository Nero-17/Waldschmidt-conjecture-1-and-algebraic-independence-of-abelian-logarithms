import Q484.Upper.ActualSampling
import Q484.CompareFull.PrincipalDigits
import Q484.MovingCompare.OrbitPrimaryScale
namespace Q484.JointCrystal
open Q484.Upper Q484.CompareFull Q484.Stopping
set_option maxRecDepth 8192
open Q484.MovingCompare
open Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000 in
theorem entry75JinPrincipal {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Group F] [Group Λ] [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    {κ₁ : Type}
    (χ : ↥full → F → Λ →* ℂˣ) (x₁ : ↥full → F → ℂ)
    (hm : Fintype.card F = m * Fintype.card Λ)
    (hmul : ∀ r a b g, χ r (a * b) g = χ r a g * χ r b g)
    (hsep : ∀ r, ∀ g : Λ, g ≠ 1 → ∃ i : F, χ r i g ≠ 1)
    (labels : ↥full → Finset κ₁) (z q : ↥full → ℂ) (t : ↥full → κ₁ → ℂ)
    (M₁ A₁ B₁ R H₁ : ℝ) (hm' : (m : ℝ) ≤ Real.exp M₁) (hM : 0 ≤ M₁)
    (hA : 0 ≤ A₁) (hB : 0 ≤ B₁) (hR : 0 ≤ R) (hH : 0 ≤ H₁)
    (hr : 1 + R ≤ Real.exp H₁) (ht : ∀ r, (labels r).card * B₁ ≤ m * M₁)
    (hn : ∀ r i, ‖x₁ r i‖ ≤ R)
    (hu : ∀ r, 2 * Real.exp (-A₁) ≤ ‖z r / q r‖)
    (hz : ∀ r i a, χ r i = χ r a → ∃ j : ℤ, ∃ l ∈ labels r,
      x₁ r i - x₁ r a = z r * ((j : ℂ) / q r + t r l))
    (hmin : ∀ r i a, χ r i = χ r a → a ≠ i → Real.exp (-B₁) ≤ ‖x₁ r i - x₁ r a‖)
    (f : ↥full → (Fin n → Fin N) → F) (hf : Function.Injective (fun i r => f r i))
    (hc : ∀ r i g, (χ r (f r i) g : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r g p).val / N))
    (hx : ∀ r i, x₁ r (f r i) = ∑ p, ((i p).val : ℂ) * H₀ r p)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    (τ : K →ₐ[ℚ] ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)

    (Wexp : ℝ) (hW : 0 ≤ Wexp)
    (hbnd : Real.exp (m * (2 * M₁ + A₁ + H₁)) ^ full.card ≤ (2:ℝ)^Wexp)
    (hdim : Fintype.card I ≤ 2^(auxU k m/2))
    (he₀ : (⌊Wexp⌋₊:ℝ) ≤ (m:ℝ)*smoothR m^d₀)
    (hB₀ : B+1 ≤ 2^((m:ℝ)*smoothR m^d₀))
    (hδ₀ : δ ≤ (1/2:ℝ)^(⌈precision 0 m (D₀ i) * smoothR m ^ ((d₀+2:ℕ):ℝ)⌉₊/8)),
    let ε := 1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^waveBit t * ⌊x^3/2⌋₊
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

    ∃ g : (Fin n → Fin N) ↪ (↥full → F),
    ∃ A : Matrix (↥full → Fin m × Λ) (↥full → F) ℂ,
    ∃ D : Matrix (↥full → F) (↥full → Fin m × Λ) ℂ,
    g = jointIndex f hf ∧ D * A = 1 ∧ A * D = 1 ∧
    (∀ i j, ‖A i j‖ ≤ (2:ℝ)^Wexp) ∧ (∀ i j, ‖D i j‖ ≤ (2:ℝ)^Wexp) ∧
    ∃ digits : Fin (n*s) × Bool → ℤ → List Ξ, ∃ E : Fin (n*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm g A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ ε) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ, digits t u = (digitLetters m d).map (encode t)) := by

  filter_upwards [principalDigits scale hk d, eventual_orbit_primary scale (by omega : 0 < k) hd₀]
    with i dig hp
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _ _ _
  intro full idx e key v H₀ rest b κ₁ χ x₁ hm hmul hsep labels z q t M₁ A₁ B₁ R H₁ hm' hM hA hB hR hH hr ht hn hu hz hmin f hf hc hx
  intro U V huv hvu τ r B δ hB' hδ Ξ Z encode Wexp hW hbnd hdim he₀ hB₀ hδ₀ ε window ρ X e₀ C R₀ q₀ P
  intro hn' hm'' hi hr' hP hsplit
  obtain ⟨g,A,D,hg,hda,hcol,ha,hd,had⟩ :=
    actualSampling full χ x₁ m hm hmul hsep labels z q t M₁ A₁ B₁ R H₁ hm' hM hA hB hR hH hr ht hn hu hz hmin f hf v H₀ hc hx
  refine ⟨g,A,D,hg,hda,had,fun i j => (ha i j).trans hbnd,fun i j => (hd i j).trans hbnd,?_⟩
  obtain ⟨_,_,_,_,hε⟩ := hp hdim he₀ hB' hB₀
  refine dig W full idx e key v H₀ rest b g A D hda hcol U V huv hvu
    τ.toRingHom r B δ hB' hδ Z encode ε ?_ hn' hm'' hi hr' hP hsplit
  exact le_trans (by gcongr) hε

#print axioms entry75JinPrincipal
end Q484.JointCrystal
