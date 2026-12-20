import Q484.JointCrystal.PairWindowN7
import Q484.JointCrystal.PairActiveModeN7
import Q484.JointCrystal.PairActiveBoundN7
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {β K : Type} [Field K] [NumberField K] {k₁ : ℕ}
    [Fintype β] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
    (h : Fin d ≃ Col I (PairIndex I))
    (ρ : Γ →* CoordinateAut (Col I (PairIndex I)) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
local notation "S₁" => allSelections (Fin k₁) (β × Fin d)
local notation "ι₀" => (Fin k₁ → Col I (PairIndex I))
open Q484.MovingCompare Q484.CompareFull
theorem pairWindowBudgetN7 (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ (Fin k₁) × β × Fin d)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (s : Ξ → ℤ)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1)
    (J₀ side : ℕ) (x P Wmax : ℝ)
    (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin k₁) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K) :
    ∀ χ₀ : G → G →* Kˣ, Function.Injective χ₀ → (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) →
    ∃ w : ↥(allSelections (Fin k₁) (β × Fin d)) → P₁ ⊕ ((Fin k₁) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => x.toAdd
    let A := letterBlocks P₀ F₁ m J J₀ letter s Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => M₁
    let direction := pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (wordRepresentation k₁ ρ g₀).toAddEquiv.toAddMonoidHom
    ∃ κ : (ZMod N)ˣ, ψ g₀ ζ = ZMod.stdAddChar κ.val ∧
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val ∧
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels β (Sg.map e₀ : Set _)),
      (∀ l, (p l).val = globalRelabel κ ((curveBoxMatrix h ρ g₀).val) l.val) ∧
    let qG := fun _ : Fin k₁ × β => curveBoxDual (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ
    let hqG := fun _ : Fin k₁ × β => curveBoxDual_bijective (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ
    ∀ (bad bad₀ L m₀ : ℕ) (C ε : ℝ),
    bad * R ^ 8 ≤ Fintype.card G →
    4 * R^3 * Fintype.card (Fin k₁ × β) ≤ R^8 →
    0 < side → side ≤ N → 4 * R^3 * (4*k*L) ≤ side →
    1 ≤ Wmax → (∀ i, (∑ j, ‖M₁ i j‖) ≤ C) → 0 ≤ ε →
    (Fintype.card (Fin k₁ × β) : ℝ) * ε * (Real.exp ((d:ℝ)*(C*m₀)) + ε)^(Fintype.card (Fin k₁ × β) - 1) ≤ tol →
    ∀ U : BoundedFrequency d m₀ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K,
    (∀ a u, ∃ H E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (U u).map (ψ g₀) = frequencyIdeal (ψ g₀) χ qG hqG (fun r => M₀ r.1) J₀ a u + H + E ∧
      H.rank ≤ bad₀ ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    bad₀ ≤ bad * (jetIndices d J₀).card →
    m₀ ≤ L →
    (∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      ∃ (pick : Fin k₁ → β × Fin d) (z : Fin k₁ → ℤ), (∀ i, (z i).natAbs ≤ m₀) ∧
      ∀ a, Z (l,a) = jointFactors e pick (fun _ => U) z a) →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h) Sg s P₀ (ψ g₀) A admissible M₀ direction side R tol Wmax := by
  intro χ₀ hinj hχ
  obtain ⟨w,hw,hden,hall,H⟩ :=
    pairWindowN7 h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e letter admissible s hright J₀ side x P Wmax ψ Z χ₀ hinj hχ
  refine ⟨w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,hζ',he,p,hp,run⟩ := H g₀
  refine ⟨κ,hζ',he,p,hp,?_⟩
  intro qG hqG bad bad₀ L m₀ C ε hbad hr hside hs hb hwmax hM hε hδ U split hrank hm data
  refine run bad bad₀ L m₀ (Real.exp ((d:ℝ)*(C*m₀))) ε hbad hr hside hs hb hwmax
    (Real.exp_pos _).le hε hδ U split hrank ?_
  intro l hl f hf
  obtain ⟨pick,z,hz,actual⟩ := data l hl f hf
  exact ⟨pick,z,hz,fun a => ⟨actual a,pairNegBoundedModeN7 hm _,
    pairActiveBoundN7 (ψ g₀) J₀ χ qG hqG M₀ e pick z hz (fun _ => hM) a⟩⟩
end Q484.JointCrystal

#print axioms Q484.JointCrystal.pairWindowBudgetN7
