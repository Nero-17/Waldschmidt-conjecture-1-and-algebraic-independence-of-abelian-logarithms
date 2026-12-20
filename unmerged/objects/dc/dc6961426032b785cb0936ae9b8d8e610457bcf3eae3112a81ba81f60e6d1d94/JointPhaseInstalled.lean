import Q484.CrystalFull.JointPhaseShift
import Q484.PositiveSection.RegisterPhysicalCore
import Q484.PositiveSection.RegisterPhysicalConstants
namespace Q484.CrystalFull
open Q484.PositiveSection Q484.Arch
open Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.Scales Filter
open scoped Classical NumberField
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem joint_shift_installed {k d d₀ : ℕ} {B : ℝ}
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (hk : 2 ≤ k)
    (hd : 0 < d) (hd₀ : k+75 ≤ d₀) (hB : 1 ≤ B) :
    ∀ᶠ i in atTop,
    let m₀ := seq i
    let aux := deg i
    let β := Fin ⌈X m₀ ^ 3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let ε := (1/2:ℝ)^(cutoff/4)
    let δ := (1/2:ℝ)^(cutoff/8)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ {κ K : Type} [Fintype κ] [DecidableEq κ]
    [Field K] [NumberField K]
    {m r : ℕ} [NeZero N]
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d)


    (τ : K →+* ℂ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N))

    (χ₀ : G → G →* Kˣ) (hχ : Function.Injective χ₀)
    (hformula : ∀ x y : G, (χ₀ x y : K) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (hdv : ∀ i j, ((1:ℕ):K) * v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1)
    (hz : ζ ^ N = 1) (hm : 0 < m)
    (bad : Finset G)
    (hb : bad.card * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)

    (hχmul : ∀ a c, χ₀ (a*c) = χ₀ a * χ₀ c)
    {I : Type} (active : I → Fin m),
    let q := fun _ : Fin k × β => fun x : G => x.toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => Multiplicative.toAdd.bijective
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let X := (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    Fintype.card X ≤ 2^(auxU k m₀/2) →
    0 < Fintype.card X →
    ∀ raw : (I × ((Fin k → ℤ) ⊕ Finset (Fin k))) × (Fin k × β) →
      Matrix (JetIndex d J × G) (JetIndex d J × G) K,
    let slot := fun t => activeEmbedding idx (targetGridKey e coord (active t))
    let P₀ := allowedLabels β (S.map (targetEquiv N e).toAddMonoidHom : Set _)
    let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
    (∀ t (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m₀) →
      ∀ a : Fin k × β,
      let u := fun i => -activeShift (slot t) z (idx.symm (a.1,a.2,i))
      let ψ := fun y : G => ZMod.stdAddChar (∑ i, (u i : ZMod N)*y.toAdd i)
      let w := (M a.1).mulVec (fun i => (u i : ℂ))
      ∃ coeff : G → (Fin d → ℕ) → K,
        raw ((t,.inl z),a) = shiftedJet (jetIndices d J) (globalJetOrder G d J) 1 coeff ∧
        ∀ y ∉ bad, ∀ i : Fin d → ℕ, (∑ j, i j) < J →
          ‖τ (coeff y i) - stationJetCoeff ψ (fun _ => w) y i‖ ≤ ε) →
    physicalOutput X I k K m₀ d₀ R δ τ
      (fun t l => letterBlocks (G := G) P₀ full m₀ L J (towerLetter slot) towerSign raw v χ ζ q (t,l))
      ideal := by
  filter_upwards [eventually_physicalInput scale hk hd hd₀ hB,
    scale.m_top.eventually (registerPhysicalBound d (show 4 < d₀ by omega) hB)] with i atPhys atBound
  intro m₀ aux β R J N L cutoff ε δ G κ K _ _ _ _ m r _ M h e S coord idx τ v hv ζ hζ χ₀ hχ hformula
    D hDM hM hD hJ P₁ Y₁ _ _ _ H₁ orb row col hdv hall hz hm bad hb hχmul
    I active q hq χ W fr rows E₀ E₁ U V u X ideal hcard hpos raw slot P₀ full approx
  have hroot := registerPhysicalRoot N τ ζ hζ
  refine registerPhysicalCore atPhys atBound M h e S coord idx τ v hv ζ hroot q hq χ
    (fun _ => hχ) D hDM hM hD hJ orb row col (by simpa using hdv) hall hz hm hb
    (fun _ _ _ => rfl) (fun _ => hχmul) active hcard hpos raw ?_
  intro t z hz' Z₀ a
  obtain ⟨coeff,hraw,hcoeff⟩ := approx t z hz' a
  have hs := joint_shift_ideal (J := J) τ ζ hroot χ₀ hformula idx (activeShift (slot t) z) a (M a.1)
  have he : Z₀ a = _ := hs
  rw [hraw,he]
  exact joint_shift_columns τ bad coeff _ (by positivity) hcoeff

end Q484.CrystalFull


