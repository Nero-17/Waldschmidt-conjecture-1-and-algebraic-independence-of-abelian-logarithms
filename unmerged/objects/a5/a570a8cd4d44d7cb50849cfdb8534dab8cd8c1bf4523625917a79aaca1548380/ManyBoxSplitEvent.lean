import Q484.JointCrystal.ManyNodeSplitAxes
import Q484.JointCrystal.ManyBoxPhysicalEvent
open Filter
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {I : Type} {d : ℕ} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
    (h : Fin d ≃ Col I (PairIndex I))


open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.HeightFull Q484.Mixed
local notation "Lab" => Labels (upperMarks (I := I))
attribute [local instance] modeLabelsFintype
open WeierstrassCurve.Affine
local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem manyBoxSplitEvent [Fintype I]
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (h₀' : Ω₀.det = modeTau) (hΩ : Ω₁.det = modeTau)
    (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart Lab) {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {a : ℝ} (ha : 0 < a)
    (d₀ : ℕ) (hd : k₁+75 ≤ d₀)
    {T₀ : ℝ} (hT : 0 ≤ T₀) (b₀ : ℕ) (C : ℝ)
    (hC : ((d₀+6:ℕ):ℝ)+1+T₀+(k₁:ℝ)+70+((b₀:ℝ)+1)+1+20 ≤ C)
    (n D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) :
    let e₁ := ((modeColumns I).trans h.symm)
    let s := columnFlip ∘ h
    let P₁ := manyNodeSplitPeriods h.symm Ω₀ Ω₁ b γ
    let χ := fun i j => (E₀ i).ζ ((E₀ i).q i j)
    let q₀ := fun i j => (E₀ i).q i j
    let M₁ := manyNodeSplitBasis h.symm Ω₀ Ω₁ b γ (manyNodeFrameCross χ q₀)
    ∀ᶠ i in atTop,
    let x := smoothR (m i)
    let P := precision a (m i) (D i)
    let P₀ := precision 0 (m i) (D i)
    let M := ⌈P₀ * x ^ ((d₀+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    let radius := (x^((b₀:ℝ)+1))⁻¹
    let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*x^C⌋₊
    let J₀ := m i * ⌈x⌉₊^(k₁+65)
    let β := Fin ⌈X (m i)^3⌉₊
    let Wmax := (2:ℝ)^((m i:ℝ)*x^((d₀+10:ℕ):ℝ))
    let N := m i ^ k₁
    ∀ [NeZero N] [Nonempty β] {T K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K] {k : ℕ}
    {E A₀ A₁ : Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [DistribMulAction (K ≃ₐ[L] K) E] [DistribMulAction (K ≃ₐ[L] K) A₀] [DistribMulAction (K ≃ₐ[L] K) A₁]
    (P₂ Q : E) (hQ : N • Q = P₂) (fixed : ∀ g : K ≃ₐ[L] K, g • P₂ = P₂)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    [DecidableEq K]
    (W₀ W₁ : WeierstrassCurve.Affine L)
    (base : E → I → A₁) (mark : ∀ i, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange K)) (φ₁ : A₁ → Point (W₁.baseChange K))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → K)


    (hq : ∀ (g : K ≃ₐ[L] K) z i, g • base z i = base (g • z) i)
    (hd' : ∀ (g : K ≃ₐ[L] K) i j, g • mark i j = mark i j)

    (he₀ : ∀ (g : K ≃ₐ[L] K) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ (g : K ≃ₐ[L] K) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (hb : ∀ (g : K ≃ₐ[L] K) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i, g (vec r z a b i) = vec r (g • z) (fun j => g • a j) (fun j => g • b j) i)
    (hc' : ∀ (g : K ≃ₐ[L] K) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i j, g (tor r z a b i j) = tor r (g • z) (fun j => g • a j) (fun j => g • b j) i j),
    let ok := manyNodeDoubleGood (N := N) (A₀ := A₀) base mark
    let v := manyNodeDoublePhysical (K:=L) (F:=K) W₀ W₁ base mark φ₀ φ₁ vec tor
    let ρ := columnProduct (columnLinear N P₂ Q hQ fixed basis) (doublePure N β₀ β₁)
    let keep := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ h ok
    let values := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ h v
    let σ := wordRepresentation k₁ ρ
    ∀
    (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) (τ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin k₁) × β × Fin d) (slot : T → Fin k₁ ↪ Fin k)

    {U₀ : Type}
    (g₂ : I ⊕ (Bool × Fin 2) → L) (Y : ∀ t, Lab t → L)
    (q : U₀ → MvPolynomial (Unit × MarkedProjection.P Lab) L)
    (pick : (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))) × (Fin k₁ × β) → U₀)

    (bad chart : Finset ((Fin d → ZMod N)))
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    (hdeg : ∀ u, (q u).totalDegree ≤ deg)
    (hcoeff : ∀ u (τ : L →+* ℂ) j, ‖τ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2)
    (hη : 0 < η) (hr : radius ≤ η)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ)
    (event : (K ≃ₐ[L] K) → Prop),
    let Z₀ := periodForms e₁ P₁ s
    let z := Z₀.manyChart E₀
    let W := fun i => frameManyW g₂ Y (signedFrame (L := L) e₁ s i)
    let pt := fun y => MarkedProjection.point (keep y) (values y)
    let G := Multiplicative (Fin d → ZMod N)
    let raw := fun u : U₀ => productJet J₀ (fun y : G => jetAtPoint (MarkedProjection.denom Lab) W q (pt y.toAdd) u)
    generatorBalls z Ω η radius ((2:ℝ)^⌈x^2⌉₊) →
    (∀ i, τ₀ (algebraMap L K (g₂ i)) = (E₀ i).g₂) →
    (∀ i j, τ₀ (algebraMap L K (Y i j)) = (E₀ i).Y ((E₀ i).q i j)) →
    (∀ y, keep y → GridManyValues τ₀.toRingHom (values y) Z₀ E₀
      (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N y) j : ℂ))) →
    ∃ χ₀ : (Multiplicative (Fin d → ZMod N)) → (Multiplicative (Fin d → ZMod N)) →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ y z : (Multiplicative (Fin d → ZMod N)), (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) ∧
    ∃ w : ↥(allSelections (Fin k₁) (β × Fin d)) → ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ) ⊕ ((Fin k₁) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : (Multiplicative (Fin d → ZMod N)) => x.toAdd
    let A := letterBlocks («G» := (Multiplicative (Fin d → ZMod N))) P₀ (collapsedFull ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ) ((Fin k₁) → β)) (m i) (jetOrder (m i)) J₀ (towerLetter slot) towerSign (fun l => raw (pick l)) w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => M₁
    let direction := pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : (K ≃ₐ[L] K), event g₀ →
    let Sg := S₀.map (σ g₀).toAddEquiv.toAddMonoidHom
    BoxStageInput (m := m i) (J := jetOrder (m i)) (J₀ := J₀) («G» := (Multiplicative (Fin d → ZMod N))) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h) Sg P₀ (Q484.Quant.orbitEmbedding τ₀ g₀).toRingHom M₀ direction side R tol A Wmax := by
  intro e₁ s P₁ χ q₀ M₁
  filter_upwards [manyBoxPhysicalEvent h M₁ scale hk₁ ha d₀ hd hT b₀ C hC
    n D₀ d₁ Q₀ F₀] with i run
  intro x P P₀ M deg B₀ radius side J₀ β Wmax N instN instβ T K L instK instNF instL instNL alg tower k
    E A₀ A₁ _ _ _ _ _ _ P₂ Q hQ fixed basis β₀ β₁ _ W₀ W₁ base mark φ₀ φ₁ vec tor hq hd' he₀ he₁ hb hc' ok v ρ keep values
    σ S₀ τ₀ ζ hζ h₀ e slot U₀ g₂ Y q pick
    bad chart hbad hc hk Ω η hpoint hdeg hcoeff hη hr hbox event Z₀ z W pt G raw hballs h₂ hY hval

  exact run (T:=T) (K:=K) (L:=L) P₂ Q hQ fixed basis β₀ β₁ W₀ W₁ base mark φ₀ φ₁ vec tor
    hq hd' he₀ he₁ hb hc' S₀ τ₀ ζ hζ h₀ e slot E₀ e₁ P₁ s
    (manyNodeSplitAxes h.symm Ω₀ Ω₁ b γ χ q₀ h₀' hΩ)
    g₂ Y q pick bad chart hbad hc hk hpoint hdeg hcoeff hη hr hbox event hballs h₂ hY hval
#print axioms manyBoxSplitEvent
end Q484.JointCrystal
