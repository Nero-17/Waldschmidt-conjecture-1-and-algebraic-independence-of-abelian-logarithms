import Q484.HeightFull.ChosenJointLeftDirect
namespace Q484.Height
open Q484.Scales Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
open MarkedProjection ComplexFactor
variable {I K F β : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)] [Field K] [Field F] [Algebra K F]
    {d N ℓ H bits D k m : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d (jetOrder m) × G
local notation "R₀" => Fin k × β
local notation "U" => (Fin k × β) × BoundedFrequency d m

theorem chosenJointLeftSample (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool) (hP : IsUnit P₀.det)
    (g₂ : K) (Y : ∀ i, J₀ i → K) (h₂ : τ (algebraMap K F g₂) = E₀.g₂)
    (hY : ∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j))
    (ok : G → Prop) (v : G → Values (F := F) J₀)
    (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K)
    (bad : Finset G) (b₀ v₀ : ℕ) (hm : 1 ≤ m) (hr : 2^40 ≤ smoothR m) (hb : max 50 (40+v₀)+1 ≤ b₀)
    {ρ V : ℝ}
    (X₀ : Set (Fin d → ℂ))
    (hX : ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀) :
    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
    let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
    let point := fun x => MarkedProjection.point (ok x) (v x)
    let denom := MarkedProjection.denom J₀
    let b := Z.chart E₀
    (∀ x, ok x → GridValues τ (v x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (0 < ρ) →
    (∀ j, AnalyticOnNhd ℂ (fun z => b z j) X₀) →
    (bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card G) →
    (∀ x ∉ bad, ok x) →
    (1 ≤ V) →
    (∀ r i, (jetOrder m : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V) →
    (V ≤ (2:ℝ)^(smoothR m ^ v₀ : ℝ)) →
    (∀ u x, x ∈ X₀ → ‖eval (b x) (MvPolynomial.map (τ.comp (algebraMap K F)) (q u)) -
      Complex.exp (sourceModeLinear u x)‖ ≤ (1/2:ℝ)^⌈(m:ℝ)*smoothR m^b₀⌉₊) →
    let values := fun u y => jetAtPoint denom W q (point y) u
    let raw := fun u => productJet (jetOrder m) (values u)
    let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card G / ⌊smoothR m⌋₊^40)
    (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (A₀) ∧
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (raw w).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) (jetOrder m) r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  intro Z M W point denom b hval hρ hana hcard hgood hV hv hV' hsmall
  have herr := family_point_jet hm (le_trans (by norm_num) hr) hb hV hV'
  have out := chosenJointLeftDirect (J:=jetOrder m) (k:=k) (β:=β) τ ζ hζ E₀ e P₀ s hP g₂ Y h₂ hY ok v q bad 50 (smoothR m) hr X₀ hX hval hρ hana hcard hgood hV hv herr hsmall
  rw [show (50:ℝ) = ((50:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact out
end Q484.Height
#print axioms Q484.Height.chosenJointLeftSample
