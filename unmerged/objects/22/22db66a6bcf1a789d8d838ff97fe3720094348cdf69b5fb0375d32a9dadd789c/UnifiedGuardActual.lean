import Q484.SignedDirection.UnifiedGuardExpand

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.Katz Q484.HeightFull MvPolynomial Filter Topology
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

theorem unifiedGuardActual (τ : F →+* ℂ) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (M : Matrix (Fin d) (Fin d) ℂ) (point : G → Unit → P J₀ → F)
    (w c : ℕ) (T C pack C₀ : ℝ) (r₀ : R₀)
    (hw : WideDyadicOutput (m:=m) τ ζ imag W (fun _ : Fin k => M) point w c T C pack C₀) :
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K)
      (degQ bitsQ : ℕ) (H : ℝ) (deleted : ℕ),
    deleted = hpDeleted d (m^k) (wideJet k m) (smoothR m) ∧
    0 ≤ H ∧ (∀ u, (q u).totalDegree ≤ degQ) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp H) ∧
    (degQ:ℝ) ≤ (m:ℝ)*smoothR m^w ∧ H + bitsQ * Real.log 2 ≤ (m:ℝ)*smoothR m^w ∧
    (deleted:ℝ) + (Fintype.card A₀:ℝ) * (2 * ((c+2:ℕ):ℝ)) / (smoothR m)^31 ≤
      C*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
    let a := fun u (x : G) j => entry77Expand (mixedJetPoly W q u j).support
      (fun t => algebraMap K F ((mixedJetPoly W q u j).coeff t))
      (guardWord (MarkedProjection.denom J₀)) (guardPure (MarkedProjection.denom J₀) (point x))
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    ∀ (r : R₀) (u : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (productJet (wideJet k m) (a u)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun _ => M) (wideJet k m) r u + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)) := by
  obtain ⟨q,D,b,H,del,hd,hH,hdeg,hbits,hψ,hD,hcost,hdel,hleft⟩ :=
    unifiedGuardWide τ ζ imag W M point w c T C pack C₀ r₀ hw
  refine ⟨q,D,b,H,del,hd,hH,hdeg,hbits,hψ,hD,hcost,hdel,?_⟩
  intro a
  exact hleft a (fun u x j _ => guardExpandJet _ W q (point x) u j)

#print axioms unifiedGuardActual
end Q484.Height
