import Q484.SignedFull.DirectSignedIncrement
import Q484.SignedFull.DirectGridLocalBounds
import Q484.SignedFull.DirectRegActualPlain
import Q484.SignedFull.RegisterMono
import Q484.SignedFull.CommonPhysicalCorrected
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async true

open Q484.TraceNext Q484.Scales Q484.Corners Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.ReceivingFull
theorem hmodels_chart_iff {I J T F Base S Y W V : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y]
    {m k₁ d power H₀ length N s L : ℕ} [NeZero (m^k₁)]
    {degree heightLoss loss Cside C₁ E t₀ : ℝ}
    (row col : J → I) (scale : ℕ) (idx : T → Option (MarkIndex I J))
    (op : W → S → Matrix Y Y (MvPolynomial T F)) {places : Finset V} (site : ↥places → W)
    (τ : F →ₐ[ℚ] ℂ) (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁))) :
    (∀ (v : ↥places) (i : MarkParam I J → Fin L) (g : F ≃ₐ[Base] F),
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
        (direction : (Fin k₁ → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) degree heightLoss m direction ∧
        Q484.CompareFull.Split.LocalizedLetters degree E (some t₀) power loss Cside C₁ S₀ g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun z => ((op (site v) z).map (chartSubstitution row col scale idx)).map (eval (fun j => gridNode F (i j)))) H₀ length N s) ↔
    (∀ (v : ↥places) (i : MarkParam I J → Fin L) (g : F ≃ₐ[Base] F),
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
        (direction : (Fin k₁ → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) degree heightLoss m direction ∧
        Q484.CompareFull.Split.LocalizedLetters degree E (some t₀) power loss Cside C₁ S₀ g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun z => (op (site v) z).map (eval (fun j => (signedSite row col scale idx i j : F)))) H₀ length N s) := by
  simp only [Q484.HeightGrid.Direct.siteLetters_chart]

#print axioms hmodels_chart_iff
end Q484.Signed.Direct
