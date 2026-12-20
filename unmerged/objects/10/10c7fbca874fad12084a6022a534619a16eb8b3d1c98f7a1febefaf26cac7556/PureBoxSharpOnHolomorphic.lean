import Q484.JointCrystal.PureBoxSharpOnNumerics
import Q484.JointCrystal.CurveBoxMargin
open Filter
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

variable {I : Type} {d : ℕ} [Fintype I] [DecidableEq I]
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)

theorem pureBoxSharpOnHolomorphic {m D : ℕ → ℕ} (scale : PaperScale m D)
    {r : ℕ} (hk₂ : 2 ≤ (2*r)) {a : ℝ} (ha : 0 < a)
    (d₀ : ℕ) (hd : (2*r)+75 ≤ d₀)
    {T₀ : ℝ} (hT : 0 ≤ T₀) (b₀ : ℕ) (C : ℝ)
    (hC : ((d₀+6:ℕ):ℝ)+1+T₀+((2*r:ℕ):ℝ)+70+((b₀:ℝ)+1)+1+20 ≤ C)
    (n D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (σ : Type) [Fintype σ] :
    ∀ᶠ i in atTop,
    let x := smoothR (m i)
    let P := precision a (m i) (D i)
    let P₀ := precision 0 (m i) (D i)
    let M := ⌈P₀ * x ^ ((d₀+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    let radius := (x^((b₀:ℝ)+1))⁻¹
    let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*x^C⌋₊
    let J₀ := m i * ⌈x⌉₊^((2*r)+65)
    let β := Fin ⌈X (m i)^3⌉₊
    let Wmax := (2:ℝ)^((m i:ℝ)*x^((d₀+10:ℕ):ℝ))
    let N := m i ^ (2*r)
    ∀ [NeZero N] [Nonempty β] {T K Γ : Type} [Field K] [NumberField K] [Group Γ] {k : ℕ}
    (ρ : Γ →* CoordinateAut (Q484.CrystalFull.Letter I) N) (J : ℕ)
    (S₀ : AddSubgroup (((Fin (2*r)) → Q484.CrystalFull.Letter I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin (2*r)) × β × Fin d) (slot : T → Fin (2*r) ↪ Fin k)
    (ψ : Γ → K →+* ℂ)
    (Z : (T × ((Fin (2*r) → ℤ) ⊕ Finset (Fin (2*r)))) × ((Fin (2*r)) × β) → Matrix (JetIndex d J₀ × (Fin d → ZMod N))
      (JetIndex d J₀ × (Fin d → ZMod N)) K)
    (bad chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    (z : (Fin d → ℂ) → σ → ℂ)
    (hη : 0 < η) (hr : radius ≤ η)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ)
    (hballs : generatorBalls z Ω η radius ((2:ℝ)^⌈x^2⌉₊))
    (event : Γ → Prop) (hz : ∀ g₀ : Γ, event g₀ → let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l : (T × ((Fin (2*r) → ℤ) ⊕ Finset (Fin (2*r)))) × (Fin (2*r) × β),
      ∃ (p : MvPolynomial σ K) (coeff : (Fin d → ZMod N) → (Fin d → ℕ) → K),
        Z l = shiftedJet (jetIndices d J₀) (globalJetOrder ((Fin d → ZMod N)) d J₀) 1 coeff ∧
        p.totalDegree ≤ deg ∧
        (∀ (τ : K →+* ℂ) j, ‖τ (p.coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2) ∧
        ∀ y : (Fin d → ZMod N), keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (coeff y i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)),
    ∃ χ₀ : (Multiplicative (Fin d → ZMod N)) → (Multiplicative (Fin d → ZMod N)) →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ y z : (Multiplicative (Fin d → ZMod N)), (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) ∧
    ∃ w : ↥(allSelections (Fin (2*r)) (β × Fin d)) → ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ ((Fin (2*r)) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin (2*r)) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates (2*r) (manyDirection I ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin (2*r)) × β => χ₀
    let Q₀ := fun _ : (Fin (2*r)) × β => fun x : (Multiplicative (Fin d → ZMod N)) => x.toAdd
    let A := letterBlocks («G» := (Multiplicative (Fin d → ZMod N))) P₀ (collapsedFull ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ((Fin (2*r)) → β)) (m i) J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin (2*r) => M₁
    let direction := pureCoordinates (2*r) (manyDirection I ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P*x^T₀)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*r) (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^T₀)) (Pwide := P) (m := m i) (J := J) (J₀ := J₀) («G» := (Multiplicative (Fin d → ZMod N))) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h) Sg P₀ (ψ g₀) M₀ direction side R tol A Wmax := by
  filter_upwards [pureBoxSharpOnNumerics (r:=r) h M₁ scale hk₂ ha d₀ hd hT
    (((d₀+6:ℕ):ℝ)+1+T₀+((2*r:ℕ):ℝ)+70+((b₀:ℝ)+1)+1) C hC,
    orbit_jet_envelope_margin scale hk₂ ha.le hT n D₀ d₁ d₀ (2*r) b₀ Q₀ F₀
      (symbolDirections M₁) σ] with i num env
  intro x P P₀ M deg B₀ radius side J₀ β Wmax N instN instβ T K Γ instK instNF instΓ k
    ρ J S₀ τ₀ ζ hζ h₀ e slot ψ Z bad chart keep hbad hc hk Ω η hpoint z hη hr hbox hballs event hz
  obtain ⟨_,_,_,_,jets⟩ := env η Ω z hη hr hbox hballs
  refine num ρ J S₀ τ₀ ζ hζ h₀ e slot ψ Z bad chart keep hbad hc hk hpoint z event ?_
  intro g₀ hev perm l
  obtain ⟨p,coeff,he,hdeg,hcoeff,hjet⟩ := hz g₀ hev l
  refine ⟨p,coeff,he,jets p (ψ g₀) 0 J₀ (F₀ * P₀) le_rfl le_rfl hdeg ?_,hjet⟩
  intro τ j
  rw [pow_zero, div_one]
  exact hcoeff τ j

#print axioms pureBoxSharpOnHolomorphic
end Q484.JointCrystal

