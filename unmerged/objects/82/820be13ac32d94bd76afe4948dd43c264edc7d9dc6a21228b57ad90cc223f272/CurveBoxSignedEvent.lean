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
theorem curveBoxSignedEvent {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {a : ℝ} (ha : 0 < a)
    (d₀ : ℕ) (hd : k₁+75 ≤ d₀)
    {T₀ : ℝ} (hT : 0 ≤ T₀) (b₀ : ℕ) (C : ℝ)
    (hC : ((d₀+6:ℕ):ℝ)+1+T₀+(k₁:ℝ)+70+((b₀:ℝ)+1)+1+20 ≤ C)
    (n D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (I₀ : Type) [Fintype I₀] (J₁ : I₀ → Type) [∀ t, Fintype (J₁ t)] :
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
    (ρ : (K ≃ₐ[L] K) →* CoordinateAut (Col I (PairIndex I)) N) (J : ℕ)
    (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) (τ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin k₁) × β × Fin d) (slot : T → Fin k₁ ↪ Fin k)

    {U₀ : Type}
    (E₀ : EllipticChart J₁) (e₁ : AnalyticIndex J₁ ≃ Fin d)
    (P₁ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool) (hM : ∀ l, algebraicMatrix e₁ (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₁ s *ᵥ
      symbolDirections (curveBoxBasis h U B mark c) l = flipLabel s (Pi.single l 1))
    (g₂ : L) (Y : ∀ t, J₁ t → L)
    (q : U₀ → MvPolynomial (Unit × MarkedProjection.P J₁) L)
    (pick : (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))) × (Fin k₁ × β) → U₀)
    (values : (Fin d → ZMod N) → Values (F := K) J₁)
    (bad chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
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
    let Z := fun l => productJet J₀ (fun y => jetAtPoint (MarkedProjection.denom J₁) W q (pt y) (pick l))
    generatorBalls z Ω η radius ((2:ℝ)^⌈x^2⌉₊) →
    τ₀ (algebraMap L K g₂) = E₀.g₂ →
    (∀ i j, τ₀ (algebraMap L K (Y i j)) = E₀.Y (E₀.q i j)) →
    (∀ y, keep y → GridValues τ₀.toRingHom (values y) Z₀ E₀
      (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N y) j : ℂ))) →
    (∀ g₀ : K ≃ₐ[L] K, event g₀ →
      let perm := (curveBoxTransport (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit).toEquiv
      ∀ y t, ∃ a : Kˣ, ∀ j, g₀ (pt y t j) = (a:K) * pt (perm y) t j) →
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
    let A := letterBlocks («G» := (Multiplicative (Fin d → ZMod N))) P₀ (collapsedFull ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ) ((Fin k₁) → β)) (m i) J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => curveBoxBasis h U B mark c
    let direction := pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : (K ≃ₐ[L] K), event g₀ →
    let Sg := S₀.map (wordRepresentation k₁ ρ g₀).toAddEquiv.toAddMonoidHom
    BoxStageInput (m := m i) (J := J) (J₀ := J₀) («G» := (Multiplicative (Fin d → ZMod N))) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h) Sg P₀ (Q484.Quant.orbitEmbedding τ₀ g₀).toRingHom M₀ direction side R tol A Wmax := by
  filter_upwards [curveBoxOnHolomorphic h U B mark c scale hk₁ ha d₀ hd hT b₀ C hC
    n D₀ d₁ Q₀ F₀ (Unit × MarkedProjection.P J₁)] with i run
  intro x P P₀ M deg B₀ radius side J₀ β Wmax N instN instβ T K L instK instNF instL instNL alg tower k
    ρ J S₀ τ₀ ζ hζ h₀ e slot U₀ E₀ e₁ P₁ s hM g₂ Y q pick values
    bad chart keep hbad hc hk Ω η hpoint hdeg hcoeff hη hr hbox event Z₀ z W pt Z hballs h₂ hY hval hproj
  refine run ρ J S₀ τ₀.toRingHom ζ hζ h₀ e slot (fun g => (Q484.Quant.orbitEmbedding τ₀ g).toRingHom)
    Z bad chart keep hbad hc hk hpoint z hη hr hbox hballs event ?_
  intro g₀ hev perm l
  have hrad : 0 ≤ radius := by
    unfold radius
    exact inv_nonneg.mpr (Real.rpow_nonneg (smoothR_pos (m i)).le _)
  refine transportBoxSigned (τ₀.toRingHom.comp g₀.toRingEquiv.toRingHom) E₀ e₁ P₁ s
    (curveBoxBasis h U B mark c) hM g₂ Y ?_ ?_ keep values q perm hη hrad
    (pick l) J₀ deg _ (hdeg _) (hcoeff _) hballs ?_
  · change τ₀ (g₀ (algebraMap L K g₂)) = _
    rw [g₀.commutes,h₂]
  · intro i j
    change τ₀ (g₀ (algebraMap L K (Y i j))) = _
    rw [g₀.commutes,hY]
  · exact manyNodeFrameGalois τ₀.toRingHom g₀ keep values perm Z₀ E₀
      (fun y => Q484.FourierCut.gridPoint (torsionEquiv d N y)) (hproj g₀ hev) hval
#print axioms curveBoxSignedEvent
end Q484.JointCrystal
