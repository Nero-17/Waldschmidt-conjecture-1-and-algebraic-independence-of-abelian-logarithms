import Q484.SingleCrystal.ChainSignedManyWideDyadicModel
import Q484.SingleCrystal.ChainManyModeActual
import Q484.SingleCrystal.ChainManyBadEventually

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor Q484.JointCrystal


theorem hpSignedManyWideDyadicActual {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : I → EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hM₁ : ∀ l, algebraicMatrix e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j) P₀ s *ᵥ symbolDirections M₁ l = flipLabel s (Pi.single l 1))
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (Λ η : I → ℤ × ℤ →+ ℂ)
    (periods : I → FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable (periods i) (S i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (S i))
    (sigma : ∀ i, SigmaPeriods (E₀ i).S (Λ i) (η i))
    (columns : ∀ i (r : Fin 2) (j : Fin d),
      P₀ j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ i (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η i (if r = 0 then (1,0) else (0,1)) else 0))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E₀ i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (origin : ∀ i, 0 ∈ S i) (marks : ∀ i j, -(E₀ i).q i j ∈ S i)
    (distinct : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k, u-v = FW.period (periods i) k → u = v)
    (axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      ((periodForms e P₀ s).z i (Pi.single a 1) = (periods i).a ∨ (periodForms e P₀ s).z i (Pi.single a 1) = -(periods i).a) ∧
      ((periodForms e P₀ s).z i (Pi.single b 1) = (periods i).b ∨ (periodForms e P₀ s).z i (Pi.single b 1) = -(periods i).b))
    (g₂ : I → K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → (∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂) →
    (∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (Cdel pack C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW g₂ Y (signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x, ok x → GridManyValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ S i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) → ok x) →
    (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
      (∀ i, FW.away (periods i) (S i) (4*(R^50)⁻¹) (Z.z i x)) →
      Z.manySafe E₀ x ∧ (∀ j, ‖Z.manyChart E₀ x j‖ ≤ R^154) ∧
      ‖Z.x x‖ ≤ R^v ∧ ∀ i, ‖Z.t i x - (E₀ i).ζ (Z.z i x)‖ ≤ R^v) →
    WideDyadicOutput τ ζ imag W M point w c T Cdel pack C₀ := by
  obtain ⟨data⟩ := hpManyModeData E₀ e P₀ Λ η periods S sigma columns period_eq zeros origin marks distinct
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (e none).isLt
  filter_upwards [hpSignedManyWideDyadicModel E₀ e P₀ s M₁ hM₁ hP htor periods S fw hadd data
    g₂ Y imag k p v b c T hk hp (by omega) hb ht,
    hp_many_geometry_eventually (p := p) _ E₀ periods S axes hd (by omega) hv] with m hm hg
  intro inst F f alg τ ζ hζ hi h₂ hY ok values Cdel pack C₀ w R Z M W point
    hpack hpack' hC₀ hreserve hval hok hphys
  exact hm F τ ζ hζ hi h₂ hY ok values Cdel pack C₀ hpack hpack' hC₀ hreserve hval
    (hg k (by omega) ok hok hphys)
#print axioms hpSignedManyWideDyadicActual
end Q484.Height

