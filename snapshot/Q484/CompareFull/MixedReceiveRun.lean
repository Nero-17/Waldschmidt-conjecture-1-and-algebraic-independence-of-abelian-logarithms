import Q484.CompareFull.MixedReceive
namespace Q484.CompareFull
open Q484.QuantTheta Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
variable {I₁ T₂ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂]
open Q484.Geometry
theorem qualitativeReceiveFalse (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M D : ℕ → ℕ) (k d p e₁ : ℕ) [Fact p.Prime]
    (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ K₀ C₀ accuracy b₀ cGrid : ℝ) (a : ℕ) (u T C : ℝ)
    (i₀ : ℕ) [NeZero (M i₀^k)]
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    {E : Type} [Field E] (ι : L →+* E) (Γ : (I₁ ⊕ T₂) → E)
    (ρ : ∀ v, E →+* receiveField K p v₀ v)
    (hcompat : ∀ v x, ρ v (ι x) = algebraMap K (receiveField K p v₀ v) (algebraMap L K x))
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (M i₀^k)))
    (hroot : ζ ^ (M i₀^k) = 1)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀^k))) (hindex : S.index = M i₀)
    (hsampled : sampledBounds (fun x => ∏ t : Fin k, periodVector τ U₀ v₁ (ιe (x t))) (M i₀) a (M i₀^k) S)
    (run : MixedFixedNodes L M D k d p e₁ E₀ K₀ C₀ accuracy I₁ T₂ ιe τ U₀ v₁ b₀ cGrid a u T C i₀
      (liftedJet L ιe) ((periodDiagonal τ U₀).submatrix ιe ιe) S ι Γ v₀)
    (data : QualitativeReceive L (M i₀) (D i₀) k d p ιe E₀ K₀ C₀ accuracy b₀ cGrid u T C K v₀
      (fun v i => ρ v (Γ i)) τ U₀ v₁ σ₀) : False := by
  unfold QualitativeReceive at data
  refine data False ?_
  intro nz nb W _ _ e₀ shift a' P cut hN r hr hr1 hrad hu row ζ' y₀ hζ' hy
    χ t₀ weights proj trim except deleted D₁ H cost A B ε H₁ H₃ A₁ hBr hweights hc hB hrw hχ hD herr hp hbad hH hlim hcost
    w W₁ b Q Y π₀ Z raw φ sample ha hz arch height hsample e left bad hbad₀ hleft hjoint hsize hZ
    ℓ a₀ a₁ hl hs hn hK hb hside hm hcount node
  have hcorrect := (projectedLeft e Z proj σ₀.toRingHom
    (autoFrequency (M i₀^k) (fun _ : Fin k => mixedPeriod ιe τ U₀ v₁) (jetOrder (M i₀)))
    bad _ hleft).2
  unfold MixedFixedNodes at run
  refine run σ₀ hindex hsampled ζ hζ hroot left hbad₀ hcorrect hjoint hsize hfield fw ρ hcompat hZ
    W e₀ shift a' P cut hN r hr hr1 hrad hu row ζ' y₀ hζ' hy
    χ t₀ weights proj trim except deleted D₁ H cost A B ε H₁ H₃ A₁ hBr hweights hc hB hrw hχ hD herr hp hbad hH hlim hcost
    ha hz arch height hsample (fun _ _ => rfl) (2^30*a₀) (K₀ - 2^30*a₀) (by ring)
    ℓ a₀ a₁ hl hs hn le_rfl (by linarith only [hK]) hb hside hm hcount ?_
  intro v hv i ψ x mat left₁ I₀
  have he : (liftedJet L ιe).map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))) =
      (jetMatrix (fun j => (x j : ℂ))).submatrix ιe ιe := by
    rw [← jetFin_eval ιe (algebraMap ℚ ℂ)]
    ext i j
    exact eval₂_lift_rat L _ _
  unfold mat
  rw [he, Matrix.submatrix_mul_equiv]
  exact node v hv i ψ
#print axioms qualitativeReceiveFalse
end Q484.CompareFull
