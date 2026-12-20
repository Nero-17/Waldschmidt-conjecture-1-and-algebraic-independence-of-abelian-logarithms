import Q484.JointCrystal.PairRealRegisterN7
import Q484.JointCrystal.PairWindowPrecisionN7
import Q484.JointCrystal.PairPureRegisterN7
import Q484.JointCrystal.PairActiveModeN7
import Q484.JointCrystal.PairWindowLettersN7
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

variable {β K : Type} [Field K] [NumberField K] {r : ℕ}
    [Fintype β] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (ρ : Γ →* CoordinateAut (Q484.CrystalFull.Letter I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin (2*r)) → β))
local notation "S₁" => allSelections (Fin (2*r)) (β × Fin d)
local notation "ι₀" => (Fin (2*r) → Q484.CrystalFull.Letter I)
open Q484.MovingCompare Q484.CompareFull
theorem pairRealPrecisionN7 (m J : ℕ) (S₀ : AddSubgroup (((Fin (2*r)) → Q484.CrystalFull.Letter I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin (2*r)) × β × Fin d)
    (J₀ side : ℕ) (x P Wmax : ℝ)
    (ψ : Γ → K →+* ℂ)
    (m₀ : ℕ) (U : BoundedFrequency d m₀ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K) :
    ∀ χ₀ : G → G →* Kˣ, Function.Injective χ₀ → (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) →
    ∃ w : ↥(allSelections (Fin (2*r)) (β × Fin d)) → P₁ ⊕ ((Fin (2*r)) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin (2*r)) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates (2*r) (manyDirection I ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × β => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × β => fun x : G => x.toAdd
    let A := letterBlocks P₀ F₁ m J J₀ (pairWindowLetterN7 e) pairWindowSignN7 (pairWindowBlocksN7 e U) w χ ζ Q₀
    let M₀ := fun _ : Fin (2*r) => M₁
    let direction := pureCoordinates (2*r) (manyDirection I ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    ∃ κ : (ZMod N)ˣ, ψ g₀ ζ = ZMod.stdAddChar κ.val ∧
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val ∧
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels β (Sg.map e₀ : Set _)),
      (∀ l, (p l).val = globalRelabel κ ((manyNodeBoxMatrix N h (ρ g₀)).val) l.val) ∧
    let qG := fun _ : Fin (2*r) × β => curveBoxDual (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ
    let hqG := fun _ : Fin (2*r) × β => curveBoxDual_bijective (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ
    ∀ (bad L : ℕ) (mass H ε Rs A₀ T₀ : ℝ),
    bad * R ^ 8 ≤ Fintype.card G →
    4 * R^3 * Fintype.card (Fin (2*r) × β) ≤ R^8 →
    0 < side → side ≤ N → 4 * R^3 * (4*k*L) ≤ side →
    0 ≤ Wmax → mass ^ Fintype.card (Fin (2*r) × β) ≤ Wmax → 0 ≤ H → 0 ≤ ε →
    0 ≤ P → 2 ≤ Rs → 0 ≤ A₀ → A₀ + 3 ≤ T₀ →
    (Fintype.card (Fin (2*r) × β) : ℝ) * (H+2) ≤ P * Rs ^ A₀ →
    ε ≤ (2:ℝ)^(-(P * Rs ^ T₀)) → 1 ≤ mass →
    (∀ a : Fin (2*r) × β, ∀ u : BoundedFrequency d m₀,
      ∃ c : (Fin d → ℤ) → ℂ, (∑ u ∈ retainedModes d L, ‖c u‖) ≤ mass ∧
        let T := fourierRegister (ψ g₀) J₀ (χ a) (qG a) (hqG a) (M₀ a.1) L c
        (∀ i j, ‖T i j‖ ≤ Real.exp H) ∧
        ∃ H E, (U u).map (ψ g₀) = T + H + E ∧ H.rank ≤ bad * (jetIndices d J₀).card ∧
          ∀ i j, ‖E i j‖ ≤ ε) →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg pairWindowSignN7 P₀ (ψ g₀) A (fun l => boundedLetter m₀ l.2) M₀ direction side R tol Wmax := by
  intro χ₀ hinj hχ
  obtain ⟨w,hw,hden,hall,run⟩ :=
    pairRealRegisterN7 h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e J₀ side x P Wmax ψ m₀ U χ₀ hinj hχ
  refine ⟨w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,hζ',he,p,hp,applyBox⟩ := run g₀
  refine ⟨κ,hζ',he,p,hp,?_⟩
  intro qG hqG bad L mass H ε Rs A₀ T₀ hbad hr hside hs hb hwmax hm hH hε hP hRs hA hT hfull hcut hm1 data
  have hδ := pairWindowPrecisionN7 hH hε hP hRs hA hT hfull hcut
  intro n₀ q hq A'
  exact @applyBox bad L mass (Real.exp H) ε hbad hr hside hs hb hwmax hm
    (Real.exp_pos _).le hε hδ hm1 (Real.one_le_exp_iff.mpr hH) data n₀ q hq A'
end Q484.JointCrystal

#print axioms Q484.JointCrystal.pairRealPrecisionN7
