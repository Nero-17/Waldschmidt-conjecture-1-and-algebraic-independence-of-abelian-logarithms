import Q484.HeightComplex.FrameModel
import Q484.SingleCrystal.ChainWidePointScale
import Q484.HeightComplex.BadBudget

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor
variable {I K F : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
  [Field K] [Field F] [Algebra K F] {d k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d ((wideJet k m)) × G
local notation "R₀" => Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "U" => (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m

def WideDyadicOutput (τ : F →+* ℂ) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (point : G → Unit → P J₀ → F)
    (w c : ℕ) (T C pack C₀ : ℝ) : Prop :=
    ∃ (q : U → MvPolynomial (Unit × P J₀) K) (degQ bitsQ : ℕ) (H : ℝ) (deleted ℓ : ℕ),
    deleted = hpDeleted d (m^k) (wideJet k m) (smoothR m) ∧
    0 ≤ H ∧ (∀ u, (q u).totalDegree ≤ degQ) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp H) ∧
    (degQ:ℝ) ≤ (m:ℝ)*smoothR m^w ∧ H + bitsQ * Real.log 2 ≤ (m:ℝ)*smoothR m^w ∧
    (deleted:ℝ) + (Fintype.card A₀:ℝ) * (2 * ((c+2:ℕ):ℝ)) / (smoothR m)^31 ≤
      C*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
    ℓ ≤ m^2 ∧ 0 < ℓ ∧ 1 ≤ smoothR m ∧ ℓ*⌊smoothR m⌋₊^40 ≤ m^k ∧
    ((3*(ℓ*⌊smoothR m⌋₊^40):ℕ):ℝ) ≤ pack*(smoothR m)^C₀ ∧
    let denom := MarkedProjection.denom J₀
    let R := ⌊smoothR m⌋₊
    let Δ := (2:ℝ)^(-((m:ℝ)*(smoothR m)^T))
    let localErr := (2:ℝ)^(-(pack*(smoothR m)^(2:ℝ)))
    let localMass := (2:ℝ)^(pack*(smoothR m)^C₀)
    let J := (wideJet k m)
    let a := fun (u : U) (x : Fin d → ZMod (m^k)) => jetAtPoint denom W q (point (.ofAdd x)) u
    (∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (productJet J (fun x : G => a (r,w) x.toAdd)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) J r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ Δ) ∧
    ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ (pol : (Fin d → ℕ) → MvPolynomial (Unit × P J₀) K)
        (chart cut : Finset G) (Ω' : Set (Fin d → ℝ)) (η' : ℝ) (H' bits' : ℕ)
        (f : (Fin d → ℂ) → ℂ),
      chart.card * R^40 ≤ Fintype.card G ∧ cut.card * R^40 ≤ Fintype.card G ∧
      retainedJets Ω' η' ℓ H' bits' J (symbolDirections (M r.1)) f ∧
      (Fintype.card (A₀):ℝ)*(1/2:ℝ)^bits' ≤ localErr ∧
      (2*(m:ℝ)^2+1)^d * 2^H' ≤ localMass ∧
      (∀ x ∉ cut, 3 * η' ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ω'ᶜ) ∧
      (∀ x ∉ chart, ∀ t, point x t (denom t) ≠ 0) ∧
      (∀ x, (∀ t, point x t (denom t) ≠ 0) → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        a (r,w) x.toAdd i = orbitBaseJet denom (point x) (pol i)) ∧
      ∀ x, (∀ t, point x t (denom t) ≠ 0) →
        3 * η' ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ω'ᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          τ (a (r,w) x.toAdd i) = holoMultiDeriv (symbolDirections (M r.1)) i f
            (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)

end Q484.Height
