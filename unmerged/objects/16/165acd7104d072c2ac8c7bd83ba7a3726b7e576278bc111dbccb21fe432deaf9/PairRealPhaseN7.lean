import Q484.JointCrystal.ManyNodeBox
import Q484.JointCrystal.CurveBoxPhase
import Q484.JointCrystal.PairRealTransportN7

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper Q484.FourierCut Q484.Smooth Q484.Readout
open Q484.Quant Q484.Mixed Q484.MovingCompare Q484.Height Q484.Arch Q484.General Q484.Stopping Q484.Crystal Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.HeightFull
variable {S L F : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealPhaseN7 (h : Fin d ≃ Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (g : F ≃ₐ[L] F) (κ : (ZMod N)ˣ) (ζ : F)
    (he : (orbitEmbedding τ g).toRingHom ζ = ZMod.stdAddChar κ.val)
    (χ₀ : G → G →* Fˣ)
    (hp : ∀ x y : G, (χ₀ x y : F) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (y : G) (t : Fin d → ℤ) :
    let R := manyNodeBoxMatrix N h (ρ g)
    realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N
      (curveBoxTransport R.val R.isUnit y.toAdd))) t =
      (orbitEmbedding τ g).toRingHom
        (globalShiftChar χ₀ (curveBoxDual R.val R.isUnit κ)
          (curveBoxDual_bijective R.val R.isUnit κ) (fun i => (t i : ZMod N)) y : F) := by
  intro R
  exact (curveBoxPhase R.val R.isUnit κ (orbitEmbedding τ g).toRingHom ζ he χ₀ hp t y).symm

#print axioms pairRealPhaseN7
end Q484.JointCrystal

