import Q484.JointCrystal.ManyNodeFrameOrbit
import Q484.JointCrystal.CurveBoxSignedEvent
import Q484.SingleCrystal.WindowLetters
import Q484.JointCrystal.ManyNodeFrameGalois
import Q484.Quant.Galois
import Q484.CrystalFull.TransportBoxSigned
import Q484.JointCrystal.CurveBoxOnHolomorphic
import Q484.JointCrystal.CurveBoxOnNumerics
import Q484.MovingCompare.OrbitJetEnvelope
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
    (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.HeightFull Q484.Mixed
local notation "Lab" => Labels (upperMarks (I := I))
attribute [local instance] modeLabelsFintype
theorem curveBoxOrbitEvent [Fintype I] {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {a : ℝ} (ha : 0 < a)
    (d₀ : ℕ) (hd : k₁+75 ≤ d₀)
    {T₀ : ℝ} (hT : 0 ≤ T₀) (b₀ : ℕ) (C : ℝ)
    (hC : ((d₀+6:ℕ):ℝ)+1+T₀+(k₁:ℝ)+70+((b₀:ℝ)+1)+1+20 ≤ C)
    (n D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) :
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
    {E A₀ : Type} [AddCommGroup E] [AddCommGroup A₀]
    [DistribMulAction (K ≃ₐ[L] K) E] [DistribMulAction (K ≃ₐ[L] K) A₀]
    (P₂ Q : E) (hQ : N • Q = P₂) (fixed : ∀ g : K ≃ₐ[L] K, g • P₂ = P₂)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (base : E → I → A₀) (marked : ∀ i, upperMarks i → A₀)
    (coords : ZMod N → E → (Bool → Fin 2 → A₀) → Values (F := K) Lab)
    (hq : ∀ (g : K ≃ₐ[L] K) z i, g • base z i = base (g • z) i)
    (hdm : ∀ (g : K ≃ₐ[L] K) i j, g • marked i j = marked i j)
    (haction : ∀ (g : K ≃ₐ[L] K) r u Y, Good (base u) marked → (∀ s i, Y s i ≠ 0) →
      MarkedProjection.transport g (coords r u Y) = coords r (g • u) (fun s i => g • Y s i)),
    let ρ := columnProduct (columnLinear N P₂ Q hQ fixed basis) (pureRepresentation N β₀)
    let rows := fun x : Fin d → ZMod N => hpOrbitInput Q basis β₀ h (.ofAdd x)
    let keep := fun x => Good (combined (base (rows x).2.1) (rows x).2.2) (marks marked)
    let values := fun x => coords (rows x).1 (rows x).2.1 (rows x).2.2
    ∀
    (σ : (K ≃ₐ[L] K) →* CoordinateAut (Fin k₁ → Col I (PairIndex I)) N)
    (hσ : σ = wordRepresentation k₁ ρ)
    (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) (τ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin k₁) × β × Fin d) (slot : T → Fin k₁ ↪ Fin k)

    {U₀ : Type}
    (E₀ : EllipticChart Lab) (e₁ : AnalyticIndex Lab ≃ Fin d)
    (P₁ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool) (hM : ∀ l, algebraicMatrix e₁ (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₁ s *ᵥ
      symbolDirections (curveBoxBasis h U B mark c) l = flipLabel s (Pi.single l 1))
    (g₂ : L) (Y : ∀ t, Lab t → L)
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
    (hbox : ∀ y ∈ Ω, ∀ j, η ≤ y j ∧ y j ≤ 1 - η)
    (event : (K ≃ₐ[L] K) → Prop),
    let Z₀ := periodForms e₁ P₁ s
    let z := Z₀.chart E₀
    let W := fun i => frameW g₂ Y (signedFrame (L := L) e₁ s i)
    let pt := fun y => MarkedProjection.point (keep y) (values y)
    let G := Multiplicative (Fin d → ZMod N)
    let raw := fun u : U₀ => productJet J₀ (fun y : G => jetAtPoint (MarkedProjection.denom Lab) W q (pt y.toAdd) u)
    generatorBalls z Ω η radius ((2:ℝ)^⌈x^2⌉₊) →
    τ₀ (algebraMap L K g₂) = E₀.g₂ →
    (∀ i j, τ₀ (algebraMap L K (Y i j)) = E₀.Y (E₀.q i j)) →
    (∀ y, keep y → GridValues τ₀.toRingHom (values y) Z₀ E₀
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
    let M₀ := fun _ : Fin k₁ => curveBoxBasis h U B mark c
    let direction := pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : (K ≃ₐ[L] K), event g₀ →
    let Sg := S₀.map (σ g₀).toAddEquiv.toAddMonoidHom
    BoxStageInput (m := m i) (J := jetOrder (m i)) (J₀ := J₀) («G» := (Multiplicative (Fin d → ZMod N))) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h) Sg P₀ (Q484.Quant.orbitEmbedding τ₀ g₀).toRingHom M₀ direction side R tol A Wmax := by
  filter_upwards [curveBoxOnHolomorphic h U B mark c scale hk₁ ha d₀ hd hT b₀ C hC
    n D₀ d₁ Q₀ F₀ (Unit × MarkedProjection.P Lab)] with i run
  intro x P P₀ M deg B₀ radius side J₀ β Wmax N instN instβ T K L instK instNF instL instNL alg tower k
    E A₀ _ _ _ _ P₂ Q hQ fixed basis β₀ base marked coords hq hdm haction ρ rows keep values
    σ hσ S₀ τ₀ ζ hζ h₀ e slot U₀ E₀ e₁ P₁ s hM g₂ Y q pick
    bad chart hbad hc hk Ω η hpoint hdeg hcoeff hη hr hbox event Z₀ z W pt G raw hballs h₂ hY hval
  subst σ
  refine run ρ (jetOrder (m i)) S₀ τ₀.toRingHom ζ hζ h₀ e slot
    (fun g => (Q484.Quant.orbitEmbedding τ₀ g).toRingHom)
    (fun l => raw (pick l)) bad chart keep hbad hc hk hpoint z hη hr hbox hballs event ?_
  intro g₀ hev perm l
  have hrad : 0 ≤ radius := inv_nonneg.mpr (Real.rpow_nonneg (smoothR_pos (m i)).le _)
  refine transportBoxSigned (τ₀.toRingHom.comp g₀.toRingEquiv.toRingHom) E₀ e₁ P₁ s
    (curveBoxBasis h U B mark c) hM g₂ Y ?_ ?_ keep values q perm hη hrad
    (pick l) J₀ deg _ (hdeg _) (hcoeff _) hballs ?_
  · change τ₀ (g₀ (algebraMap L K g₂)) = _
    rw [g₀.commutes,h₂]
  · intro i j
    change τ₀ (g₀ (algebraMap L K (Y i j))) = _
    rw [g₀.commutes,hY]
  · exact manyNodeFrameOrbit P₂ Q hQ fixed basis β₀ h τ₀.toRingHom g₀
      base marked coords hq hdm haction Z₀ E₀ hval
#print axioms curveBoxOrbitEvent
end Q484.JointCrystal
