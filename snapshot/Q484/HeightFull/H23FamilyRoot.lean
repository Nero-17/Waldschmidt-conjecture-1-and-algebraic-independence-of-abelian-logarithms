import Q484.HeightFull.ChosenTowerOrientation

namespace Q484.HeightGrid
open Q484.Height

theorem h23FamilyRoot {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [CharZero L] [Algebra K L] (τ : L →ₐ[K] ℂ)
    (fields : ℕ → IntermediateField K L) (N : ℕ → ℕ) (nz : ∀ i, N i ≠ 0)
    (raw : ∀ i, ZMod (N i) ≃+ killedBy (N i) (Additive (fields i)ˣ)) :
    ∃ root : ∀ i, ZMod (N i) ≃+ killedBy (N i) (Additive (fields i)ˣ),
      ∀ i, ((τ.comp (fields i).val).restrictScalars ℚ) ((root i 1).val.toMul : fields i) =
        Complex.exp (2 * Real.pi * Complex.I / (N i : ℂ)) := by
  refine Classical.axiomOfChoice (β := fun i : ℕ => ZMod (N i) ≃+ killedBy (N i) (Additive (fields i)ˣ))
    (r := fun i e => ((τ.comp (fields i).val).restrictScalars ℚ) ((e 1).val.toMul : fields i) =
      Complex.exp (2 * Real.pi * Complex.I / (N i : ℂ))) ?_
  intro i
  letI : NeZero (N i) := ⟨nz i⟩
  exact chosenTowerRoot (raw i) (τ.comp (fields i).val).toRingHom

#print axioms h23FamilyRoot
end Q484.HeightGrid
