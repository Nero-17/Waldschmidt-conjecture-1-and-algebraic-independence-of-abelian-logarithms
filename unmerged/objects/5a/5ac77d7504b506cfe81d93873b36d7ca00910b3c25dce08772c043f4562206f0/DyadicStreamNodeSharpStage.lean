import Q484.SingleCrystal.DyadicStreamNodeExpansion
import Q484.SingleCrystal.DyadicStreamManyDirection
import Q484.SingleCrystal.DyadicStreamManyJetData
import Q484.JointCrystal.MovingManySharpStage
import Q484.JointCrystal.PureBoxSharpStage
open Q484.SingleCrystal Q484.CompareFull Q484.Mixed Q484.Local
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 12000000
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
theorem streamNodeSharpStage [Nonempty β] (m J : ℕ) (S₀ : AddSubgroup (((Fin (2*r)) → Q484.CrystalFull.Letter I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin (2*r)) × β × Fin d) (slot : T → Fin (2*r) ↪ Fin k)
    (J₀ side : ℕ) (x P power Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    {V : Type} (y : V → K) (π : Equiv.Perm G)
    (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial V K)
    (w : (Fin (2*r) → Fin d) → MvPolynomial V K)
    (pick : T → Fin (2*r) → β × Fin d) (t : T)
    (χ₀ : G → G →* Kˣ) (hχ : ∀ a b : G, (χ₀ a b : K) = ζ ^ (∑ i, a.toAdd i * b.toAdd i).val)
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
      retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) 1 z) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (MvPolynomial.eval y (poly u (π a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × β => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × β => fun x : G => x.toAdd
    let op := fun u => waveShear (productPerm d J₀ π) (productJet J₀ (poly u))
    let base := fun a => (modelReplacement P₀ F₁ m J J₀ (fun _ => op) w χ ζ Q₀ a).map (MvPolynomial.eval y)
    let A := fun l => ((rawExpansion (m:=m) e pick t l).map base).prod
    let M₀ := fun _ : Fin (2*r) => M₁
    let direction := fun g₀ i => ψ g₀ (MvPolynomial.eval y (w i))
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P*x^power)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg P₀ (ψ g₀) M₀ (direction g₀) side R tol A Wmax := by
  let coeff := fun l : Ξ × (Fin (2*r) × β) =>
    Sum.elim (fun f => if l.2.2 = (pick l.1.1 l.2.1).1 then
      fun a i => MvPolynomial.eval y (poly (activeFrequency (m:=m) e (pick l.1.1) f l.2) (π a) i)
      else fun (_ : G) i => if i = 0 then (1:K) else 0)
      (fun _ => fun (_ : G) i => if i = 0 then (1:K) else 0) l.1.2
  let Z := fun l => productJet J₀ (coeff l)
  have hdata : ∀ g₀ : Γ, event g₀ →
      let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l, ∃ (p : MvPolynomial σ K) (c : G → (Fin d → ℕ) → K),
        Z l = productJet J₀ c ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (c a i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
    intro g₀ hev perm
    exact streamManyJetData e pick π poly y (ψ g₀) Ω η (symbolDirections M₁) z
      (fun a => keep a.toAdd) (fun a => Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)))
      (hz g₀ hev).1 (hz g₀ hev).2
  obtain ⟨χ',hinj,hpair,hformula⟩ := curveBoxCharacter d τ₀ ζ hζ h₀
  have hc' := streamCharacterUnique ζ χ' χ₀ hformula hχ
  subst χ'
  let W := movingDirection β (fun i => MvPolynomial.eval y (w i))
  obtain ⟨den,bound,_,hden,hbound,hall⟩ := movingDirection_bounds W
  intro e₀ P₀ χ Q₀ op base A M₀ direction R tol g₀ hev Sg
  have hw : ∀ g : Γ, event g → ∀ c j, ψ g (W c j) =
      expandMatrix (fullSelectionIndices (Fin (2*r)) (β × Fin d))
        (fullDirectionMatrix β (direction g)) c j := by
    intro g _ i j
    exact congrFun (congrFun (movingDirection_map β (fun i => MvPolynomial.eval y (w i)) (ψ g)) i) j
  have ha : A = letterBlocks P₀ F₁ m J J₀ (towerLetter slot) towerSign Z W χ ζ Q₀ :=
    streamNodeExpansion P₀ F₁ m J J₀ π poly w χ ζ Q₀ e pick t y slot τ₀
  rw [ha]
  exact movingManySharpStage (r:=r) h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e slot J₀ side x P power Wmax ψ Z L H b
    budget hL bad chart keep hbad hc hk hpoint z event hdata χ₀ hinj hpair hχ W direction hw
    den hden bound hbound hall g₀ hev

#print axioms streamNodeSharpStage
end Q484.JointCrystal
