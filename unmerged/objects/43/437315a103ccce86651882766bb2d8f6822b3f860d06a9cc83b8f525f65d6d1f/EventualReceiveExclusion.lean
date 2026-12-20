import Q484.CompareFull.MixedReceiveRun
import Q484.Readout.JetBridge
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
open Q484.Mixed Q484.Division Q484.Geometry NumberField
open scoped CategoryTheory.MonObj
variable (T I : Type) [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq T]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
open scoped NumberField
open IsDedekindDomain
open Matrix
open Q484.QuantTheta

theorem eventual_receive_exclusion (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (M D : ℕ → ℕ) (k : ℕ) {d : ℕ} {p : ℕ} [Fact p.Prime]
    (ef : ℕ) (E₁ K₂ C₀ accuracy : ℝ) (index : Fin d ≃ Letter (I ⊕ T))
    (ω : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (v : I ⊕ T → ℂ)
    (b₀ cGrid u T₁ C₂ : ℝ) (hω : ω ≠ 0) (hU : IsUnit U.det) (mt : Tendsto M atTop atTop) :
    ∀ᶠ r in atTop, ∀ [NeZero (M r ^ k)]
      {F : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F]
      (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
      {B : Type} [Field B] (τ : K →+* B) (Γ : I ⊕ T → B)
      (ρ : ∀ w, B →+* receiveField F p v₀ w)
      (hρ : ∀ w x, ρ w (τ x) = algebraMap F (receiveField F p v₀ w) (algebraMap K F x))
      (σ₀ : F →ₐ[ℚ] ℂ) (ζ : F) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (M r ^ k)))
      (hroot : ζ ^ (M r ^ k) = 1)
      (bound : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (M r : ℝ)^ef)
      (fw : Q484.Local.complexBallApproximation F)
      (receive : QualitativeReceive K (M r) (D r) k d p index E₁ K₂ C₀ accuracy b₀ cGrid u T₁ C₂ F v₀
        (fun w l => ρ w (Γ l)) ω U v σ₀)
      (A : (Fin k → Fin d) → MvPolynomial (I ⊕ T) K)
      (S : AddSubgroup ((Fin k → Fin d) → ZMod (M r ^ k))) (hindex : S.index = M r)
      (hsampled : ∀ [NeZero (M r ^ k)] [Fintype S],
        sampledBounds (fun x => ∏ i, (periodVector ω U v ∘ index) (x i)) (M r) k (M r ^ k) S),
      MixedAnalyticNodes K M D k d p ef E₁ K₂ C₀ accuracy I T
        (pureCoordinates k ((algebraMap ℚ K) ∘ jetDirection (I ⊕ T) ℚ ∘ index)) A b₀ cGrid k u T₁ 1 C₂ r
        (liftedJet K index) ((periodDiagonal ω U).submatrix index index) S τ Γ v₀ → False := by
  filter_upwards [mixedFixedNodes K M D k d p ef E₁ K₂ C₀ accuracy I T index ω U v b₀ cGrid k u T₁ C₂ hω hU mt]
    with r fixed
  run_tac do dbg_trace "LP_TACTIC 48"
  intro nz F _ _ _ _ v₀ _ _ B _ τ Γ ρ hρ σ₀ ζ hζ hroot bound fw receive A S hindex hsampled grid
  run_tac do dbg_trace "LP_TACTIC 49"
  have origin : pureCoordinates k ((algebraMap ℚ K) ∘ jetDirection (I ⊕ T) ℚ ∘ index) =
      fun w => ∏ a, jetDirection (I ⊕ T) K (index (w a)) := by
    funext w
    apply Finset.prod_congr rfl
    intro a _
    simpa using congrFun (jetDirection_cast (I ⊕ T) K) (index (w a))
  run_tac do dbg_trace "LP_TACTIC 55"
  letI : Fintype S := Fintype.ofFinite S
  run_tac do dbg_trace "LP_TACTIC 56"
  have hb := @hsampled nz (inferInstance : Fintype S)
  run_tac do dbg_trace "LP_TACTIC 57"
  refine qualitativeReceiveFalse K M D k d p ef index E₁ K₂ C₀ accuracy b₀ cGrid k u T₁ C₂ r
    F v₀ τ Γ ρ hρ ω U v σ₀ ζ hζ hroot bound fw S hindex hb ?_ receive
  run_tac do dbg_trace "LP_TACTIC 59"
  refine fixed A (liftedJet K index) ((periodDiagonal ω U).submatrix index index) S τ Γ v₀ ?_
  run_tac do dbg_trace "LP_TACTIC 60"
  rw [← origin]
  run_tac do dbg_trace "LP_TACTIC 61"
  exact grid

#print axioms eventual_receive_exclusion
end Q484.OneEquation
