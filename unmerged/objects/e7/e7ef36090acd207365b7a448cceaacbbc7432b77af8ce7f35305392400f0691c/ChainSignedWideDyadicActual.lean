import Q484.SingleCrystal.ChainSignedWideDyadicModel
import Q484.HeightComplex.ModeDataActual
import Q484.HeightComplex.DyadicModel
import Q484.HeightComplex.BadEventually
import Q484.HeightComplex.DyadicFamily
import Q484.HeightComplex.DyadicGeometry
import Q484.HeightComplex.DyadicFrame
import Q484.HeightComplex.DirectionBudget
import Q484.HeightComplex.PrincipalModeData

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


theorem hpSignedWideDyadicActual {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (lift : I → Fin 2 → ℂ) (γ : ∀ i, J₀ i → ℂ)
    (s : Fin d → Bool) (hΩ : (twistPeriods Λ η).det = twistTau)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hM₁ : ∀ l, algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods Λ η) lift γ) s *ᵥ symbolDirections M₁ l = flipLabel s (Pi.single l 1))
    (periods : FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable periods (S i)) (hadd : ∀ i, FW.Addition periods E₀ i (S i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    (origin : ∀ i, 0 ∈ S i) (marks : ∀ i j, -E₀.q i j ∈ S i)
    (distinct : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k, u-v = FW.period periods k → u = v)
    (axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      ((periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single a 1) = periods.a ∨ (periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single a 1) = -periods.a) ∧
      ((periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single b 1) = periods.b ∨ (periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single b 1) = -periods.b))
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (Cdel pack C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameW g₂ Y (Q484.JointCrystal.signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x, ok x → GridValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ S i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period periods t) → ok x) →
    (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
      (∀ i, FW.away periods (S i) (4*(R^50)⁻¹) (Z.z i x)) →
      Z.safe E₀ x ∧ (∀ j, ‖Z.chart E₀ x j‖ ≤ R^154) ∧
      ‖Z.x x‖ ≤ R^v ∧ ∀ i, ‖Z.t i x - E₀.ζ (Z.z i x)‖ ≤ R^v) →
    WideDyadicOutput τ ζ imag W M point w c T Cdel pack C₀ := by
  obtain ⟨data⟩ := hpModeData E₀ e Λ η lift γ periods S sigma period_eq zeros origin marks distinct
  have hP := analytic_unit e (twistPeriods Λ η) lift γ (by
    rw [hΩ]; exact isUnit_iff_ne_zero.mpr tau_ne)
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (e none).isLt
  filter_upwards [hpSignedWideDyadicModel E₀ e _ s M₁ hM₁ hP (analytic_torus _ _ _ _) periods S fw hadd data
    g₂ Y imag k p v b c T hk hp (by omega) hb ht,
    hp_geometry_eventually (p := p) _ E₀ periods S axes hd (by omega) hv] with m hm hg
  intro inst F f alg τ ζ hζ hi h₂ hY ok values Cdel pack C₀ w R Z M W point
    hpack hpack' hC₀ hreserve hval hok hphys
  exact hm F τ ζ hζ hi h₂ hY ok values Cdel pack C₀ hpack hpack' hC₀ hreserve hval
    (hg k (by omega) ok hok hphys)
#print axioms hpSignedWideDyadicActual
end Q484.Height

