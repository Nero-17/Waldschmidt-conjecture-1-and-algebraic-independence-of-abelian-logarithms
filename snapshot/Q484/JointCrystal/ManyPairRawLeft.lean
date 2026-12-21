import Q484.SingleCrystal.ChainWideDyadicOutput
import Q484.CompareFull.AutoFrequency
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout
open Q484.HeightFull MvPolynomial Filter Q484.Scales MarkedProjection ComplexFactor
open scoped Classical Matrix
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {I K F : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
  [Field K] [Field F] [Algebra K F] {d k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d (wideJet k m) × G
local notation "R₀" => Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊

def ManyPairRawLeft (τ : F →+* ℂ) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (M : Matrix (Fin d) (Fin d) ℂ) (pt : G → Unit → P J₀ → F)
    (w : ℕ) (T C : ℝ) : Prop :=
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K)
      (degQ bitsQ : ℕ) (H : ℝ) (bad : ℕ),
    0 ≤ H ∧ (∀ u, (q u).totalDegree ≤ degQ) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp H) ∧
    (degQ:ℝ) ≤ (m:ℝ)*smoothR m^w ∧ H + bitsQ * Real.log 2 ≤ (m:ℝ)*smoothR m^w ∧
    (bad:ℝ) ≤ C*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    ∀ (r : R₀) (u : BoundedFrequency d m),
    ∃ A E : Matrix A₀ A₀ ℂ,
      (productJet (wideJet k m) (fun x => jetAtPoint (denom J₀) W q (pt x) u)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun _ => M) (wideJet k m) r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T))

theorem WideDyadicOutput.rawLeft {τ : F →+* ℂ} {ζ : F} {imag : K}
    {W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K}
    {M : Matrix (Fin d) (Fin d) ℂ} {pt : G → Unit → P J₀ → F}
    {w c : ℕ} {T C pack C₀ : ℝ}
    (data : WideDyadicOutput (k:=k) (m:=m) τ ζ imag W (fun _ => M) pt w c T C pack C₀)
    (r₀ : R₀) : ManyPairRawLeft (k:=k) (m:=m) τ ζ imag W M pt w T C := by
  obtain ⟨q,D,b,H,bad,l,_,hH,hd,hb,hh,hD,hb',hbad,_,_,hr,_,_,run,_⟩ := data
  refine ⟨fun u => q (r₀,u),D,b,H,bad,hH,fun u => hd (r₀,u),fun u => hb (r₀,u),
    fun ψ u => hh ψ (r₀,u),hD,hb',?_,?_⟩
  · have hR : 0 < smoothR m := zero_lt_one.trans_le hr
    exact (le_add_of_nonneg_right (by positivity)).trans hbad
  intro χ hx r u
  exact run χ hx r₀ u

#print axioms WideDyadicOutput.rawLeft
end Q484.Height
