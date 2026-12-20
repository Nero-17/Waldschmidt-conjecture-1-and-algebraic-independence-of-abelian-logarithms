import Q484.JointCrystal.PairRealBoundedN7
import Q484.JointCrystal.PairWindowSlotN7
import Q484.JointCrystal.PairWindowPrecisionN7
import Q484.JointCrystal.PairRealJetsN7
import Q484.JointCrystal.PairWindowNormN7
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.General Q484.CrystalFull Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
    
    {d N k : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (ρ : Γ →* CoordinateAut (Q484.CrystalFull.Letter I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
variable (level : ℕ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin (2*r)) → (Fin ⌈X level ^ 3⌉₊)))
local notation "S₁" => allSelections (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d)
local notation "ι₀" => (Fin (2*r) → Q484.CrystalFull.Letter I)
open Q484.MovingCompare Q484.CompareFull
theorem pairRealScaleN7 (m J : ℕ) (S₀ : AddSubgroup (((Fin (2*r)) → Q484.CrystalFull.Letter I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin (2*r)) × (Fin ⌈X level ^ 3⌉₊) × Fin d)
    (J₀ L : ℕ) (P Wmax : ℝ)
    (ψ : Γ → K →+* ℂ)
    (m₀ : ℕ) (U : BoundedFrequency d m₀ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K) :
    ∀ χ₀ : G → G →* Kˣ, Function.Injective χ₀ → (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) →
    ∃ w : ↥(allSelections (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d)) → P₁ ⊕ ((Fin (2*r)) → (Fin ⌈X level ^ 3⌉₊)) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d))
      (fullDirectionMatrix (Fin ⌈X level ^ 3⌉₊) (pureCoordinates (2*r) (manyDirection I ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels (Fin ⌈X level ^ 3⌉₊) (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × (Fin ⌈X level ^ 3⌉₊) => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × (Fin ⌈X level ^ 3⌉₊) => fun x : G => x.toAdd
    let A := letterBlocks P₀ F₁ m J J₀ (pairWindowLetterN7 e) pairWindowSignN7 (pairWindowBlocksN7 e U) w χ ζ Q₀
    let M₀ := fun _ : Fin (2*r) => M₁
    let direction := pureCoordinates (2*r) (manyDirection I ℂ ∘ h)
    let R := ⌈gridY level⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    ∃ κ : (ZMod N)ˣ, ψ g₀ ζ = ZMod.stdAddChar κ.val ∧
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val ∧
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels (Fin ⌈X level ^ 3⌉₊) (Sg.map e₀ : Set _)),
      (∀ l, (p l).val = globalRelabel κ ((manyNodeBoxMatrix N h (ρ g₀)).val) l.val) ∧
    let qG := fun _ : Fin (2*r) × (Fin ⌈X level ^ 3⌉₊) => curveBoxDual (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ
    let hqG := fun _ : Fin (2*r) × (Fin ⌈X level ^ 3⌉₊) => curveBoxDual_bijective (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ
    ∀ (bad b₀ : ℕ) (uMax ε A₀ T₀ : ℝ),
    bad * R ^ 8 ≤ Fintype.card G →
    0 < d → 2 ≤ 2*r → 2 ≤ gridY level → 0 < L →
    L ≤ level * ⌈smoothR level⌉₊^b₀ → ⌈smoothR level⌉₊^(b₀+40) ≤ level →
    (16:ℝ) * ((d * (2*r) * ⌈X level ^ 3⌉₊ : ℕ) : ℝ) ≤ smoothR level →
    level^(2*r) ≤ N →
    0 ≤ Wmax → Real.exp uMax ^ Fintype.card (Fin (2*r) × (Fin ⌈X level ^ 3⌉₊)) ≤ Wmax →
    0 ≤ ε → 0 ≤ uMax → 0 ≤ P → 2 ≤ smoothR level → 0 ≤ A₀ → A₀+3 ≤ T₀ →
    (Fintype.card (Fin (2*r) × (Fin ⌈X level ^ 3⌉₊)) : ℝ) * (uMax+2) ≤ P * smoothR level ^ A₀ →
    ε ≤ (2:ℝ)^(-(P*smoothR level ^ T₀)) →
    ∀ (Ω : Set (Fin d → ℝ)) (η C : ℝ) (m₁ H b : ℕ)
      (grid : G → Fin d → Fin N) (v : Fin d → Fin d → ℂ) (badSet : Finset G),
    (∀ a : Fin (2*r) × (Fin ⌈X level ^ 3⌉₊), ∀ g (t : Fin d → ℤ),
      realPhase (Q484.FourierCut.gridPoint (grid g)) t =
        ψ g₀ (globalShiftChar (χ a) (qG a) (hqG a) (fun i => (t i : ZMod N)) g : K)) →
    (∀ t : Fin d → ℤ, complexSymbol v axisFrequency t = M₁ *ᵥ (fun i => (t i : ℂ))) →
    0 ≤ C → (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) →
    L ≤ m₁^2 → badSet.card ≤ bad →
    (∀ g ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (grid g)) Ωᶜ) →
    (∀ u : BoundedFrequency d m₀,
      ∃ (coeff : G → (Fin d → ℕ) → K) (f : (Fin d → ℂ) → ℂ),
      U u = shiftedJet (jetIndices d J₀) (globalJetOrder G d J₀) 1 coeff ∧
      retainedJets Ω η L H b J₀ v f ∧
      ∀ g ∉ badSet, ∀ n : Fin d → ℕ, (∑ i, n i) ≤ J₀ →
        ψ g₀ (coeff g n) = holoMultiDeriv v n f
          (fun j => (Q484.FourierCut.gridPoint (grid g) j : ℂ)) / ∏ i, ((n i).factorial : ℂ)) →
    (d:ℝ) * Real.log (2 * (m₁:ℝ)^2 + 1) + H * Real.log 2 +
      J₀ * Real.log (1 + C * (m₁:ℝ)^2) ≤ uMax →
    (1 / 2 : ℝ)^b ≤ ε →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg pairWindowSignN7 P₀ (ψ g₀) A (fun l => boundedLetter m₀ l.2) M₀ direction ⌈(L:ℝ)*smoothR level^40⌉₊ R tol Wmax := by
  intro χ₀ hinj hχ
  obtain ⟨w,hw,hden,hall,step⟩ :=
    pairRealBoundedN7 h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e J₀ ⌈(L:ℝ)*smoothR level^40⌉₊
      (gridY level) P Wmax ψ m₀ U χ₀ hinj hχ
  refine ⟨w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,hζ',he,p,hp,run⟩ := step g₀
  refine ⟨κ,hζ',he,p,hp,?_⟩
  intro qG hqG bad b₀ uMax ε A₀ T₀ hbad hd hk hy hL hcut hs hslots hN hwmax hm hε hU hP hRs hA hT hfull hprec
  obtain ⟨hr,hside,hupper,hfee⟩ := pairWindowSlotN7 e hd hk hy hL hcut hs hslots
  have hδ := pairWindowPrecisionN7 hU hε hP hRs hA hT hfull hprec
  exact run bad L uMax ε hbad hr hside (hupper.trans hN) hfee hwmax hm hε hδ hU

#print axioms pairRealScaleN7
end Q484.JointCrystal
