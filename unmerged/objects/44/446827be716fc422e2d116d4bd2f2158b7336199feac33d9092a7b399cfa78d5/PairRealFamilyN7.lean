import Q484.JointCrystal.PairRealIdentityN7
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper Q484.FourierCut Q484.Smooth Q484.Readout
open Q484.Quant Q484.Mixed Q484.MovingCompare Q484.Height Q484.Arch Q484.General Q484.Stopping
open Q484.CompareFull Matrix
variable {S L F : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealFamilyN7 (h : Fin d ≃ Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (ζ : Fˣ) (hζ : (ζ : F) ^ N = 1)
    (h₀ : τ (ζ : F) = Complex.exp (2 * Real.pi * Complex.I / N)) :
    ∃ χ₀ : G → G →* Fˣ, Function.Injective χ₀ ∧
      (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
      (∀ x y : G, χ₀ x y = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      (∀ {k m : ℕ} {β : Type} [Fintype β] (J : ℕ)
        (V : Matrix (Fin d) (Fin d) ℂ) (r : Fin k × β) (u : BoundedFrequency d m),
        frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
          (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J r u =
        globalShiftLetter J (fun y : G =>
          realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N y.toAdd)) (-u.val))
          (V *ᵥ (fun i => -(u.val i : ℂ)))) ∧
      ∀ g : F ≃ₐ[L] F,
      (∃ κ : (ZMod N)ˣ, (orbitEmbedding τ g).toRingHom (ζ : F) = ZMod.stdAddChar κ.val ∧
        (orbitEmbedding τ g).toRingHom (ζ : F) =
          Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val) ∧
      ∀ κ : (ZMod N)ˣ, (orbitEmbedding τ g).toRingHom (ζ : F) = ZMod.stdAddChar κ.val →
      ∀ (y : G) (t : Fin d → ℤ),
      let R := manyNodeBoxMatrix N h (ρ g)
      realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N
        (curveBoxTransport R.val R.isUnit y.toAdd))) t =
        (orbitEmbedding τ g).toRingHom
          (globalShiftChar χ₀ (curveBoxDual R.val R.isUnit κ)
            (curveBoxDual_bijective R.val R.isUnit κ) (fun i => (t i : ZMod N)) y : F) := by
  obtain ⟨_,_,_,_,χ₀,hinj,hmul,hp,phase⟩ := pairRealIdentityN7 h ρ τ ζ hζ h₀
  refine ⟨χ₀,hinj,hmul,hp,?_,?_⟩
  · intro k m β _ J V r u
    exact pairRealIdentityModeN7 (J := J) τ χ₀ phase V r u
  intro g
  refine ⟨shiftStandardUnit τ.toRingHom ζ hζ h₀ (orbitEmbedding τ g).toRingHom,?_⟩
  intro κ he
  refine pairRealPhaseN7 h ρ τ g κ ζ he χ₀ ?_
  intro x y
  rw [hp, Units.val_pow_eq_pow_val] <;> rfl

#print axioms pairRealFamilyN7
end Q484.JointCrystal
