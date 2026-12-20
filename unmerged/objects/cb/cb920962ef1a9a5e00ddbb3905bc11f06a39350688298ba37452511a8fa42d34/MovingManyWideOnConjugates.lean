import Q484.JointCrystal.ManyNodeBox
import Q484.JointCrystal.ManyArithmeticBlock
import Q484.JointCrystal.PureBoxWideTower
import Q484.JointCrystal.CurveBoxPhase
import Q484.JointCrystal.CurveBoxCharacter
import Q484.JointCrystal.CurveBoxUnion
import Q484.JointCrystal.CurveBoxPresented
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

variable {β K : Type} [Field K] [NumberField K] {r : ℕ}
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
theorem movingManyWideOnConjugates (m J : ℕ) (S₀ : AddSubgroup (((Fin (2*r)) → Q484.CrystalFull.Letter I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ (Fin (2*r)) × β × Fin d)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (s : Ξ → ℤ)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1)
    (J₀ side : ℕ) (x P Pwide Wmax : ℝ)
    (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin (2*r)) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (L H b : ℕ) (K₁ : ℝ)
    (hx : 2 ≤ x) (hr : 4 * ⌈x⌉₊^3 * Fintype.card (Fin (2*r) × β) ≤ ⌈x⌉₊^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * ⌈x⌉₊^3 * (4*k*L) ≤ side)
    (hbound : 0 ≤ Wmax) (hK : 0 ≤ K₁)
    (hm : ((2 * (m : ℝ)^2 + 1)^d * 2^H) ^ Fintype.card (Fin (2*r) × β) ≤ Wmax)
    (hδ : (Fintype.card (Fin (2*r) × β) : ℝ) * (1/2:ℝ)^b *
      (((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + K₁ * L)^J₀ +
        (1/2:ℝ)^b)^(Fintype.card (Fin (2*r) × β) - 1) ≤ (2:ℝ)^(-3*P))
    (hL : L ≤ m ^ 2) (hv : ∀ i, (∑ j, ‖symbolDirections M₁ i j‖) * (2 * Real.pi) ≤ K₁)
    (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    {σ : Type} (z : (Fin d → ℂ) → σ → ℂ)
    (event : Γ → Prop) (hz : ∀ g₀ : Γ, event g₀ → let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : Fin (2*r) × β,
      ∃ (p : MvPolynomial σ K) (coeff : G → (Fin d → ℕ) → K),
        Z (l,a) = shiftedJet (jetIndices d J₀) (globalJetOrder G d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ y : Fin d → ZMod N, keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (coeff (Multiplicative.ofAdd y) i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ))
    (χ₀ : G → G →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
    (hmain : ∀ y z : G, (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (w : ↥(allSelections (Fin (2*r)) (β × Fin d)) → P₁ ⊕ ((Fin (2*r)) → β) → K)
    (direction : Γ → (Fin (2*r) → Fin d) → ℂ)
    (hw : ∀ g₀ : Γ, event g₀ → ∀ c j, ψ g₀ (w c j) = expandMatrix (fullSelectionIndices (Fin (2*r)) (β × Fin d))
      (fullDirectionMatrix β (direction g₀)) c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (bound : ℝ) (hbound₀ : 0 ≤ bound) (hall : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (w i j)‖ ≤ bound) :
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × β => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × β => fun x : G => x.toAdd
    let A := letterBlocks («G» := G) P₀ F₁ m J J₀ letter s Z w χ ζ Q₀
    let M₀ := fun _ : Fin (2*r) => M₁
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxWideFiber (Pwide := Pwide) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg s P₀ (ψ g₀) A admissible M₀ (direction g₀) side R tol Wmax := by
  intro e₀ P₀ χ Q₀ A M₀ R tol g₀ hev Sg
  obtain ⟨κ,hζ',he⟩ := shiftStandardUnit τ₀ ζ hζ h₀ (ψ g₀)
  obtain ⟨p,hlabel⟩ := manyNodeBoxLabel r N h (ρ g₀) β κ S₀
  refine boxWideFiber_of_letters (Pwide := Pwide) (J₀ := J₀) (m := m) (J := J) («G» := G) (k := k)
    (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg s P₀ (ψ g₀) A letter admissible M₀ (direction g₀) e side R tol
    (fun _ => curveBoxDual (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ) (fun _ => curveBoxDual_bijective (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ)
    χ (fun _ => hinj) p κ ((manyNodeBoxMatrix N h (ρ g₀)).val) hlabel ζ hζ' Q₀
    (fun _ => curveBoxDual_matrix (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ)
    (fun _ => curveBoxDual_mul (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ) (fun _ => hχ)
    w (hw g₀ hev) den hden hbound₀ hall Wmax ?_
    (fun l hl mask heq => ⟨hright l hl mask heq,
      letterBlocks_right («G» := G) P₀ F₁ m J J₀ letter s Z w χ ζ Q₀ l mask heq⟩)
  let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
  obtain ⟨hu,hu',hkeep⟩ := curveBoxUnion perm bad chart keep hbad hc hk hpoint
  refine curveBoxPresented (Sg.map e₀) P₀ (ψ g₀) letter s admissible Z w χ ζ Q₀
    (fun _ => curveBoxDual (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ)
    (fun _ => curveBoxDual_bijective (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ) M₁ e p
    (fun _ => curveBoxDual_mul (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ) (fun _ => hχ)
    x hx side L perm (bad ∪ chart.map perm.toEmbedding) hu hr hp hs hb hbound hK hm hδ hL
    (fun _ => curveBoxPhase (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit κ (ψ g₀) ζ hζ' χ₀ hmain)
    hv hu' z ?_
  intro l hl f hf' a
  obtain ⟨p',coeff,he',hret,hjet⟩ := hz g₀ hev l hl f hf' a
  exact ⟨p',coeff,he',hret,fun g hg => hjet g.toAdd (hkeep _ hg) (hu' _ hg)⟩
end Q484.JointCrystal






#print axioms Q484.JointCrystal.movingManyWideOnConjugates




