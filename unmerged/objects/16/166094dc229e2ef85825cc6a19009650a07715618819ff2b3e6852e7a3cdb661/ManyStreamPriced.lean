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
theorem manyStreamPriced {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c : ℕ) (hd : 0 < d) (C₀ A₀ u T : ℝ) (hu : ((k+71:ℕ):ℝ) ≤ u) (ht : max u 1 + 3 ≤ T) :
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
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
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
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^waveBit t * ⌊x^3/2⌋₊
    (∀ l, (expand l).length ≤ k) ∧ (∀ l, Z l = ((expand l).map single).prod) ∧
    ∃ digits : Fin (n*s) × Bool → ℤ → List ((Fin (n*s) × Bool) × RawDigit k),
    ∃ E : Fin (n*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤
        (Fintype.card I : ℝ) / smoothR m^10) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ tol) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ (t,l) = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ, digits t u = (digitLetters m d).map (Prod.mk t)) := by
  have hk' : 0 < k := by omega
  filter_upwards [manyStreamPrincipal scale hk d c, manyStreamNorm scale hk' d A₀,
    manyStreamBig scale hk hd, principalInstallBudget scale hk hd (C₀+2*(c:ℝ)),
    manyStreamError scale hk' u 1 ht] with i ready norms big bud err
  intro m N s x β J J₀ H n slots nz F K G _ _ _ _ _ _ _ U₀ h S slotsEq
  intro P₁ σ full Λ W coord row idx χ phase coeff ζ raw corr enum labels box I v H₀ right
  intro f A D hda hA τ D₁ hv hζ hq hχ hDM B₁ hB' hM hD hB₁ c₀ b₁ hb₁ hdv hall hroot hpos
  intro rad ε bad hb₀ hb hqmul hχmul hleft hn₀ hm hi hU Wexp t₀ hw hw' hdim
  obtain ⟨hx,hc,hn,hedge,hregs,_,hmax,_⟩ := bud
  obtain ⟨hH,hz,hJ,hr,hs,he,hcost,hmask,hend⟩ := norms hB' hB₁ hb₁ hb₀
  let z := (2:ℝ)^((m:ℝ)*rad^(k+70))
  let dim := (Fintype.card (box × Subtype labels × (Fin k × β → JetIndex d J₀ × G)):ℝ)
  have hdimeq : dim = (Fintype.card I:ℝ) := by
    simp only [dim,I,Fintype.card_prod,Fintype.card_fun,mul_pow]
    ring
  have hr₁ : 1 ≤ rad := by linarith only [show 8 ≤ rad from hx]
  have hdim' : dim ≤ z := by
    rw [hdimeq]
    exact (hmax _ hdim).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (show 45 ≤ k+70 by omega)) (Nat.cast_nonneg _)))
  have hbound := hend dim (by unfold dim; positivity) hdim'
  have hup : max z (dim*((dim*(z*z))*z)) ≤ 2^((m:ℝ)*rad^u) := by
    refine hbound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    rw [← Real.rpow_natCast rad (k+71)]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ hu
  have hz₀ := zero_le_one.trans hz
  obtain ⟨hδ,htol⟩ := err hw hw' hdim hregs hz₀ ((le_max_left _ _).trans hup) (hz.trans (le_max_left _ _)) hup
  exact ready U₀ h S slotsEq coord row idx χ phase coeff ζ raw corr f A D hda hA τ D₁ hd hv hζ hq hχ hDM
    hB' hM hD hH hr hJ hb₁ hdv hall hroot hpos _ hδ hx hc hb hn hedge hz₀
    (show 0 ≤ ε by unfold ε; positivity) le_rfl hqmul hχmul big hz hcost hmask hleft
    (fun t w hw₀ => principalShiftNorm τ.toRingHom J₀ χ phase hq (fun a => U₀ a.1) slotsEq
      (activeEmbedding slotsEq (targetGridKey enum coord (gridActive t))) w hw₀ (fun a => hM a.1) hB' hH hs he)
    hn₀ hm hi hU Wexp t₀ htol
#print axioms manyStreamPriced
end Q484.MovingCompare
