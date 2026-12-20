import Q484.HeightFull.Rank61JointRoot
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height.MarkedProjection Q484.FourierCut
open scoped Classical

theorem n6RootColumns {F B I : Type} [Field F] [NumberField F]
    [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (β : killedBy N B ≃+ ZMod N × ZMod N) :
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
      (∀ (σ : F →ₐ[ℚ] ℂ) (a : ZMod N), σ ((root a).val.toMul : F) =
        Complex.exp ((↑(r σ a).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) (β' : killedBy N B ≃+ ZMod N × ZMod N)
        (w : Col I (PairIndex I) → ZMod N),
        let w' := chosenBasisChange β β' (r σ) w
        (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
        ∀ j, σ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ))) := by
  obtain ⟨r,hr⟩ := rank61JointRootExp root
  refine ⟨r, hr, fun σ β' w => ?_⟩
  dsimp only
  refine ⟨chosenBasisChange_base β β' (r σ) w, ?_⟩
  intro j
  rw [chosenBasisChange_split]
  exact hr σ _

#print axioms n6RootColumns
end Q484.HeightFull
