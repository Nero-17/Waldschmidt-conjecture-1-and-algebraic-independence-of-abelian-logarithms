import Q484.SingleCrystal.ChainSignedWideDyadicActual
import Q484.HeightComplex.DyadicActual
import Q484.HeightComplex.PoleAxes
import Q484.HeightComplex.PoleMarks
import Q484.HeightComplex.ChartPhysical

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


theorem hpSignedWideDyadicMarked {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (lift : I → Fin 2 → ℂ) (γ : ∀ i, J₀ i → ℂ)
    (s : Fin d → Bool) (hΩ : (twistPeriods Λ η).det = twistTau)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hM₁ : ∀ l, algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods Λ η) lift γ) s *ᵥ symbolDirections M₁ l = flipLabel s (Pi.single l 1))
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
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
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks E₀ i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period periods t) → ok x) →
    WideDyadicOutput τ ζ imag W M point w c T Cdel pack C₀ := by
  let A := periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s
  have axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      (A.z i (Pi.single a 1) = periods.a ∨ A.z i (Pi.single a 1) = -periods.a) ∧
      (A.z i (Pi.single b 1) = periods.b ∨ A.z i (Pi.single b 1) = -periods.b) := by
    intro i
    refine ⟨logIndex e i 0, logIndex e i 1, by simp [logIndex], ?_, ?_⟩
    · unfold A
      rw [hpPoleAxis]
      split <;> simp [twistPeriods,period_eq,FW.period]
    · unfold A
      rw [hpPoleAxis]
      split <;> simp [twistPeriods,period_eq,FW.period]
  filter_upwards [hpSignedWideDyadicActual E₀ e Λ η lift γ s hΩ M₁ hM₁ periods (hpPoleMarks E₀) fw hadd sigma
    period_eq zeros (hpPoleOrigin E₀) (fun i j => (hpPoleSigns E₀ i j).2)
    (hpPoleDistinct E₀ periods π period free) axes g₂ Y imag k p v b c T hk hp hv hb ht,
    A.physical E₀ periods (hpPoleMarks E₀) sigma.simple zeros (hpPoleOrigin E₀)
      (hpPoleSigns E₀) add hv] with m hm hphys
  intro inst F f alg τ ζ hζ hi h₂ hY ok values Cdel pack C₀ w R Z M W point
    hpack hpack' hC₀ hreserve hval hok
  exact hm F τ ζ hζ hi h₂ hY ok values Cdel pack C₀ hpack hpack' hC₀ hreserve hval hok hphys
#print axioms hpSignedWideDyadicMarked
end Q484.Height
