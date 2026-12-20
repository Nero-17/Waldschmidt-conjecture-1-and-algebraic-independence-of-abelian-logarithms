import Q484.HeightFull.RankStopLeftFamily
import Q484.HeightComplex.DyadicMarked
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


theorem rankStopLeftMarked {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (lift : I → Fin 2 → ℂ) (γ : ∀ i, J₀ i → ℂ)
    (s : Fin d → Bool) (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : 51 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀),
    let R := smoothR m

    let Z := periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods Λ η) lift γ) s)
    let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (∀ x, ok x → GridValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks E₀ i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period periods t) → ok x) →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (q u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let denom := MarkedProjection.denom J₀
      let entries := fun u y => jetAtPoint denom W q (point y) u
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => M t.1) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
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
  filter_upwards [rankStopLeftActual E₀ e Λ η lift γ s hΩ periods (hpPoleMarks E₀) fw hadd sigma
    period_eq zeros (hpPoleOrigin E₀) (fun i j => (hpPoleSigns E₀ i j).2)
    (hpPoleDistinct E₀ periods π period free) axes g₂ Y imag k p v b hk hp hv hb ht,
    A.physical E₀ periods (hpPoleMarks E₀) sigma.simple zeros (hpPoleOrigin E₀)
      (hpPoleSigns E₀) add hv] with m hm hphys
  intro inst F f alg τ ζ hζ hi h₂ hY ok values R Z M W point hval hok
  exact hm F τ ζ hζ hi h₂ hY ok values hval hok hphys
#print axioms rankStopLeftMarked
end Q484.Height
