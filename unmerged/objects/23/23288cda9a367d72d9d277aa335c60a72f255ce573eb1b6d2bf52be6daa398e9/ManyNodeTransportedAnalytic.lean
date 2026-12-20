import Q484.JointCrystal.ManyNodeTransportedMode
namespace Q484.JointCrystal
open Q484.Height Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical Q484.QuantTheta
open scoped Classical Matrix
set_option maxHeartbeats 1400000
variable {d N J m : ℕ} [NeZero N] {F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodeTransportedAnalytic (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (D : Matrix (Fin d) (Fin d) ℂ) (w : BoundedFrequency d m)
    (κ : (ZMod N)ˣ) (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Fˣ)
    (hχ : ∀ x y : G, (χ x y : F) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (a : G → (Fin d → ℕ) → F) (bad : Finset G) {δ : ℝ} (hδ : 0 ≤ δ)
    {ρ B ε : ℝ} (hρ : 0 < ρ) (hB : 1 ≤ B)
    (hv : ∀ i, (J : ℝ) * ‖symbolDirections D i‖ ≤ ρ * B) (he : ε * B^J ≤ δ)
    (f : (Fin d → ℂ) → ℂ)
    (hlocal : ∀ y ∉ bad,
      let x := fun i => (gridPoint (residuePoint (curveBoxTransport M hM y.toAdd)) i : ℂ)
      (∀ z ∈ Metric.closedBall x ρ, AnalyticAt ℂ f z) ∧
      (∀ z ∈ Metric.closedBall x ρ, ‖f z - Complex.exp (sourceModeLinear w z)‖ ≤ ε) ∧
      ∀ j : Fin d → ℕ, (∑ i, j i) < J →
        τ (a y j) = holoMultiDeriv (symbolDirections D) j f x / (∏ i, ((j i).factorial : ℂ))) :
    ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (physicalRegister J a).map τ =
        globalShiftLetter J (fun y => τ (globalShiftChar χ (curveBoxDual M hM κ)
          (curveBoxDual_bijective M hM κ) (fun j => -(w.val j : ZMod N)) y : F))
          (D *ᵥ (fun j => -(w.val j : ℂ))) + L + E ∧
      L.rank ≤ Fintype.card (JetIndex d J) * bad.card ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  refine manyNodeTransportedMode M hM D w κ τ ζ hζ χ hχ a bad hδ ?_
  intro y hy
  obtain ⟨ha,hs,hj⟩ := hlocal y hy
  exact hpApproxRow D w (curveBoxTransport M hM y.toAdd) f (fun j => τ (a y j))
    hρ hB hv he ha hs hj

#print axioms manyNodeTransportedAnalytic
end Q484.JointCrystal
