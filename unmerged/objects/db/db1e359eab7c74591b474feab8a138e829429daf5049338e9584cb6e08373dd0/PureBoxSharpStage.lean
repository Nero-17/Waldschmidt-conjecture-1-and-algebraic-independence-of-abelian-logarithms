import Q484.JointCrystal.ManyNodeBox
import Q484.JointCrystal.ManyArithmeticBlock
import Q484.JointCrystal.PureBoxWideOnAtScale
import Q484.Upper.BoxSharpStageInput
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

variable {T β K : Type} [Field K] [NumberField K] {r : ℕ}
    [Fintype β] [DecidableEq β]
    {N k d : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (ρ : Γ →* CoordinateAut (Q484.CrystalFull.Letter I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin (2*r)) → β))
local notation "S₁" => allSelections (Fin (2*r)) (β × Fin d)
local notation "ι₀" => (Fin (2*r) → Q484.CrystalFull.Letter I)
local notation "Ξ" => (T × ((Fin (2*r) → ℤ) ⊕ Finset (Fin (2*r))))
theorem pureBoxSharpStage [Nonempty β] (m J : ℕ) (S₀ : AddSubgroup (((Fin (2*r)) → Q484.CrystalFull.Letter I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin (2*r)) × β × Fin d) (slot : T → Fin (2*r) ↪ Fin k)
    (J₀ side : ℕ) (x P power Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin (2*r)) × β) → Matrix (JetIndex d J₀ × (Fin d → ZMod N))
      (JetIndex d J₀ × (Fin d → ZMod N)) K)
    (L H b : ℕ)
    (budget :
      let t₀ := Fintype.card (Fin (2*r) × β)
      let mass := (2*(m:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ x ∧ 4*⌈x⌉₊^3*t₀ ≤ ⌈x⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin (2*r) × β × Fin d) → 4*⌈x⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^b*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^b)^(t₀-1) ≤ (2:ℝ)^(-3*P*x^power)))
    (hL : L ≤ m ^ 2)
    (bad chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    {σ : Type} (z : (Fin d → ℂ) → σ → ℂ)
    (event : Γ → Prop) (hz : ∀ g₀ : Γ, event g₀ → let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l : Ξ × (Fin (2*r) × β),
      ∃ (p : MvPolynomial σ K) (coeff : (Fin d → ZMod N) → (Fin d → ℕ) → K),
        Z l = shiftedJet (jetIndices d J₀) (globalJetOrder ((Fin d → ZMod N)) d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ y : (Fin d → ZMod N), keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (coeff y i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ y z : G, (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) ∧
    ∃ w : ↥(allSelections (Fin (2*r)) (β × Fin d)) → P₁ ⊕ ((Fin (2*r)) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin (2*r)) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates (2*r) (manyDirection I ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × β => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × β => fun x : G => x.toAdd
    let A := letterBlocks («G» := G) P₀ F₁ m J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin (2*r) => M₁
    let direction := pureCoordinates (2*r) (manyDirection I ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P*x^power)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg P₀ (ψ g₀) M₀ direction side R tol A Wmax := by
  obtain ⟨χ₀,hinj,hχ,hformula,w,hw,hden,hall,model⟩ :=
    pureBoxWideOnAtScale (r:=r) h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e slot J₀ side x (P*x^power) P Wmax ψ Z L H b
      (by simpa only [mul_assoc (-3:ℝ) P] using budget) hL bad chart keep hbad hc hk hpoint z event hz
  refine ⟨χ₀,hinj,hχ,hformula,w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ hev Sg
  unfold tol
  rw [mul_assoc (-3:ℝ) P]
  exact boxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
    (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg P₀ (ψ g₀) M₀ direction side R ((2:ℝ)^(-3*(P*x^power))) A Wmax
    (model g₀ hev)

end Q484.JointCrystal


#print axioms Q484.JointCrystal.pureBoxSharpStage




