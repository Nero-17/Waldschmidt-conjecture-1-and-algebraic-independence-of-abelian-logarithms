import Q484.JointCrystal.ManyNodeInstalled
import Q484.JointCrystal.ManyNodeLettersFixed
namespace Q484.PositiveSection
open Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.Scales Filter
open scoped Classical NumberField
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 370000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

open Q484.JointCrystal Q484.MovingCompare
theorem manyNodeCombined (k d d₀ m₀ aux : ℕ) (B : ℝ) (run : physicalInput k d d₀ m₀ aux B) :
    let β := Fin ⌈X m₀ ^ 3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let ε := (1/2:ℝ)^(cutoff/4)
    let δ := (1/2:ℝ)^(cutoff/8)
    let z := (2:ℝ)^((m₀:ℝ)*R^(k+70))
    let G := Multiplicative (Fin d → ZMod N)
    ∀ {κ K : Type} [Fintype κ] [DecidableEq κ]
    [NeZero k] [Nonempty β] [Field K] [NumberField K]
    {m r : ℕ} [NeZero N]
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d)


    (τ : K →+* ℂ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (hdv : ∀ i j, v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1)
    (hz : ζ ^ N = 1) (hm : 0 < m)
    {B₀ : ℝ} {bad : ℕ}
    (hb : bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
    (hB₀ : 1 ≤ B₀) (hbound : B₀+1 ≤ (2:ℝ)^((m₀:ℝ)*R^(d₀-4)))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    {I : Type} (active : I → Fin m),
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
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let σ := (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)
    ∀ {cc exponent : ℕ} (hm₀ : 1 ≤ m₀) (hexp : 29 ≤ exponent) (hr : 4 ≤ R) (hcc : (cc:ℝ) ≤ R)
      (hu : ((auxU k m₀/2 : ℕ):ℝ) ≤ R) (hlen : ((k*(3*2^k):ℕ):ℝ) ≤ R)
      (mix : CurveMixResult (Fin k) β σ N k d m₀ L J cc R
      ((m₀:ℝ)*R^((exponent+130:ℕ):ℝ)) ((m₀:ℝ)*R^((exponent+135:ℕ):ℝ)))
      {A : Type} (base : A → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      (input : CurveShiftInput m₀ exponent cc R base)
      (pick : Ξ × (Fin k × β) → A),
    let raw := fun p => base (pick p)
    let sign := fun t : Ξ => Sum.elim (fun _ => (1:ℤ))
      (fun mask : Finset (Fin k) => -((-1:ℤ)^(k-mask.card))) t.2
    let Z := letterBlocks (Ξ:=Ξ) (k:=k) (K:=K) (G:=G)
      (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))
      (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J
      Prod.snd sign raw v χ ζ q
    (∀ t (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m₀) →
      let Z₀ := globalShiftIdeal τ J χ q hq (fun a => M a.1) idx
        (activeShift (activeEmbedding idx (targetGridKey e coord (active t))) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ B₀) ∧
      let T := fun a => raw ((t,Sum.inl z),a)
       ∀ a, ∃ L E' : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (T a).map τ = Z₀ a + L + E' ∧ L.rank ≤ bad * (jetIndices d J).card ∧
          ∀ i j, ‖E' i j‖ ≤ ε) →
    physicalOutput X I k K m₀ d₀ R δ τ (fun t l => Z (t,l)) ideal ∧
    let budget := (m₀:ℝ)*R^((exponent+135:ℕ):ℝ)
    ∃ corr : Matrix X X K,
      ((1-corr).rank:ℝ) * R^29 ≤ Fintype.card X * (8 * (cc:ℝ)) ∧
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t z, (digits t z).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun a => Z a * corr) digits budget ((2:ℝ)^budget)) := by
  intro β R J N L cutoff ε δ z G κ K _ _ _ _ _ _ m r _ M h e S coord idx τ v hv ζ hζ q hq χ hχ D hDM hM hD hJ P₁ Y₁ _ _ _ H₁ orb row col hdv hall hz hm B₀ bad hb hB₀ hbound hqmul hχmul I active W fr rows E₀ E₁ U V u X ideal hx hp Ξ σ cc exponent hm₀ hexp hr hcc hu hlen mix A base input pick raw sign Z hs
  refine @And.intro (physicalOutput X I k K m₀ d₀ R δ τ (fun t l => Z (t,l)) ideal) (
    let budget := (m₀:ℝ)*R^((exponent+135:ℕ):ℝ)
    ∃ corr : Matrix X X K,
      ((1-corr).rank:ℝ) * R^29 ≤ Fintype.card X * (8 * (cc:ℝ)) ∧
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t z, (digits t z).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun a => Z a * corr) digits budget ((2:ℝ)^budget))) ?_ ?_
  · exact (manyNodeInstalled k d d₀ m₀ aux B run (G:=G) (K:=K) (κ:=κ) (m:=m) (r:=r) (P₁:=P₁) (Y₁:=Y₁) (H₁:=H₁) (I:=I) (bad:=bad) (B₀:=B₀) M h e S coord idx τ v hv ζ hζ q hq χ hχ D hDM hM hD hJ orb row col hdv hall hz hm hb hB₀ hbound hqmul hχmul active hx hp raw hs)
  · have ans := (manyNodeLettersFixed (T:=I) (S:=A) (N:=N) (β:=β) (σ:=σ) (K:=K) (m:=m₀) (k:=k) (d:=d) (J:=L) (J₀:=J) (cc:=cc) (exponent:=exponent) (R:=R) rfl hm₀ hexp hr hcc hu hlen mix
      (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))
      (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) ζ hz χ hχ base input pick v hdv hall q hp hx)
    exact ans

end Q484.PositiveSection







