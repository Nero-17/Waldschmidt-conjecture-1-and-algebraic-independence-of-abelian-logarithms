import Q484.HeightComplex.ModeRows
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open scoped Classical Matrix
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {d N J k m : ℕ} [NeZero N] {β F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d J × G
local notation "R₀" => Fin k × β

theorem hpLeftApprox (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (a : (R₀) × BoundedFrequency d m → (Fin d → ZMod N) → (Fin d → ℕ) → F)
    (bad : (R₀) → BoundedFrequency d m → Finset G)
    (f : (R₀) → BoundedFrequency d m → (Fin d → ℂ) → ℂ)
    {deleted : ℕ} {ε ρ B δ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 < ρ) (hB : 1 ≤ B)
    (hv : ∀ t i, (J : ℝ)*‖symbolDirections (M t) i‖ ≤ ρ*B)
    (herr : ε * B^J ≤ δ)
    (hbad : ∀ r w, Fintype.card (JetIndex d J) * (bad r w).card ≤ deleted)
    (hrow : ∀ r w, ∀ y ∉ bad r w,
      let x := fun i => (gridPoint (residuePoint y.toAdd) i : ℂ)
      (∀ z ∈ Metric.closedBall x ρ, AnalyticAt ℂ (f r w) z) ∧
      (∀ z ∈ Metric.closedBall x ρ, ‖f r w z - Complex.exp (sourceModeLinear w z)‖ ≤ ε) ∧
      ∀ j, (∑ i, j i) ≤ J → τ (a (r,w) y.toAdd j) =
        holoMultiDeriv (symbolDirections (M r.1)) j (f r w) x / ∏ i, ((j i).factorial : ℂ)) :
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    ∀ (r : R₀) (w : BoundedFrequency d m),
    ∃ D E : Matrix A₀ A₀ ℂ, (productJet J (fun x : G => a (r,w) x.toAdd)).map τ =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
        (fun t => M t.1) J r w + D + E ∧
      D.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  refine hpLeftRows M τ ζ hζ a bad hδ hbad ?_
  intro r w y hy
  obtain ⟨ha,he,hj⟩ := hrow r w y hy
  exact hpApproxRow (M r.1) w y.toAdd (f r w) (fun j => τ (a (r,w) y.toAdd j))
    hρ hB (hv r.1) herr ha he (fun j hj' => hj j hj'.le)

#print axioms hpLeftApprox
end Q484.Height
