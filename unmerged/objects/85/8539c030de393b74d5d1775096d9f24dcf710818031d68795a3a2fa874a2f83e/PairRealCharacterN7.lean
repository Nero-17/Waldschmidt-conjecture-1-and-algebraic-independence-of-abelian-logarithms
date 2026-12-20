import Q484.JointCrystal.PairRealPhaseN7
import Q484.Readout.ShiftStandard
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper Q484.FourierCut Q484.Smooth Q484.Readout
open Q484.Quant Q484.Mixed Q484.MovingCompare Q484.Height Q484.Arch Q484.General Q484.Stopping Q484.Crystal Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.HeightFull
variable {S L F : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealCharacterN7 (h : Fin d ≃ Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (ζ : F) (hζ : ζ ^ N = 1)
    (h₀ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    ∃ χ₀ : G → G →* Fˣ, Function.Injective χ₀ ∧
      (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
      (∀ x y : G, (χ₀ x y : F) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val) ∧
      ∀ g : F ≃ₐ[L] F,
      (∃ κ : (ZMod N)ˣ, (orbitEmbedding τ g).toRingHom ζ = ZMod.stdAddChar κ.val ∧
        (orbitEmbedding τ g).toRingHom ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val) ∧
      ∀ κ : (ZMod N)ˣ, (orbitEmbedding τ g).toRingHom ζ = ZMod.stdAddChar κ.val →
      ∀ (y : G) (t : Fin d → ℤ),
      let R := manyNodeBoxMatrix N h (ρ g)
      realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N
        (curveBoxTransport R.val R.isUnit y.toAdd))) t =
        (orbitEmbedding τ g).toRingHom
          (globalShiftChar χ₀ (curveBoxDual R.val R.isUnit κ)
            (curveBoxDual_bijective R.val R.isUnit κ) (fun i => (t i : ZMod N)) y : F) := by
  obtain ⟨χ₀,hinj,hmul,hmain⟩ := curveBoxCharacter d τ.toRingHom ζ hζ h₀
  refine ⟨χ₀,hinj,hmul,hmain,?_⟩
  intro g
  exact ⟨shiftStandardUnit τ.toRingHom ζ hζ h₀ (orbitEmbedding τ g).toRingHom,
    fun κ he => pairRealPhaseN7 h ρ τ g κ ζ he χ₀ hmain⟩

#print axioms pairRealCharacterN7
end Q484.JointCrystal
