import Q484.MixedFull.DivisionAt
import Q484.HeightFull.OrbitGridBox
namespace Q484.Height
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

theorem orbitDivisionAt {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type} [Field L] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty Copies]
    (D : ℝ) (e₁ power c₀ : ℕ) (E C₀ u T A C : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (e : Fin d ≃ κ) (act : (F ≃ₐ[L] F) →* CoordinateAut κ (m^k))
    (direction : Fin d → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Copies × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (h₀ : (Fin k → Fin d) → F)
    (hdir : globalFullTransform M (fun i => σ (h₀ i)) = fun x => ∏ t, direction (x t))
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*h₀ i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (corr : Matrix A₀ A₀ F) (bad : ℕ)
    (hbad : ((bad + (1-corr).rank : ℕ):ℝ) ≤ C*((smoothR m)^30)⁻¹*Fintype.card A₀)
    (hleft : ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun a => M a.1) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (den : Ideal (𝓞 F)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den ((left r w * corr) i j))
    (hsize : ∀ r w (τ : F →+* ℂ) i j, ‖τ ((left r w * corr) i j)‖ ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a₁ : ℕ) (hℓ : ℓ ≤ m^2) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hrank : (1-corr).rank * ⌊smoothR m⌋₊^31 ≤ a₁ * Fintype.card A₀) :
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∃ U W : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ t, W t * U t = 1) ∧
      globalFullTransform U (fun i => τ (h₀ i)) = (fun x => ∏ t, direction (x t)) ∧
      (∀ t i j, ‖U t i j‖ ≤ (m:ℝ)^power) ∧
      (∀ t i j, ‖W t i j‖ ≤ (m:ℝ)^power) ∧
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ (a : G → (Fin d → ℕ) → F) (chart cut : Finset G)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (f : (Fin d → ℂ) → ℂ),
      left r w = shiftedJet (jetIndices d (jetOrder m)) (globalJetOrder G d (jetOrder m)) 1 a ∧
      chart.card * R^40 ≤ Fintype.card G ∧ cut.card * R^40 ≤ Fintype.card G ∧
      retainedJets Ω η ℓ H bits (jetOrder m) (symbolDirections (U r.1)) f ∧
      (Fintype.card A₀:ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ 2^(P*(smoothR m)^C₀) ∧
      (∀ x ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) ∧
      ∀ x ∉ chart, let y := act γ (x.toAdd ∘ e.symm);
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (y ∘ e))) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          τ (a x i) = holoMultiDeriv (symbolDirections (U r.1)) i f
            (fun j => (Q484.FourierCut.gridPoint (residuePoint (y ∘ e)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) →
    ModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*(2*d+2:ℕ) + 2^30*a₁)
      C₀ u T A C S (fun γ => orbitGridUnit e (act γ)) direction := by
  intro R P hside jets
  refine division_model_at D e₁ power c₀ E C₀ u T A C S (fun γ => orbitGridUnit e (act γ))
    direction σ imag himag idx M V hVM h₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv
    hall hb₁ left corr bad hbad hleft den hne hlog hden hsize hfield fw ℓ (2*d+2) a₁
    hl hs hn hrank hside ?_
  intro γ ng
  obtain ⟨U,W,hwu,huw,hu,hw,hjets⟩ := jets γ ng
  refine ⟨U,W,hwu,huw,hu,hw,?_⟩
  intro r w
  obtain ⟨a,chart,cut,Ω,η,H,bits,f,he,hc,ht,hjet,hε,hW,htube,hg⟩ := hjets r w
  have hr : 0 < R := Nat.floor_pos.mpr hs
  exact orbitGridBox (orbitEmbedding σ γ).toRingHom e (act γ) (U r.1) (W r.1) (hwu _)
    hl hr hn hℓ (Equiv.refl G) (fun x => residuePoint x.toAdd) (fun _ => rfl)
    (left r w) a he chart cut (keep := fun x => x ∉ chart) hc ht f hjet hε hW
    (fun _ h => h) htube hg

#print axioms orbitDivisionAt
end Q484.Height

