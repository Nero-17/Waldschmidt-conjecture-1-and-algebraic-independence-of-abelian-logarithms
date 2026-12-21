import Q484.HeightFull.ChosenTowerOrientation
import Q484.HeightFull.ChosenBasisChange

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid

theorem rank61JointRoot {F : Type} [Field F] [NumberField F] {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) :
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
      ∀ (σ : F →ₐ[ℚ] ℂ) (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ] (a : ZMod N),
        σ ((root a).val.toMul : F) =
          algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (r σ a)).val.toMul : L) := by
  choose normalized h using fun σ : F →ₐ[ℚ] ℂ => chosenTowerRoot root σ.toRingHom
  refine ⟨fun σ => root.trans (normalized σ).symm, ?_⟩
  intro σ L _ _ _ a
  have eq := chosenGeneratorRoot σ.toRingHom (normalized σ) (h σ) L
    ((normalized σ).symm (root a))
  rw [AddEquiv.apply_symm_apply] at eq
  exact eq

theorem rank61JointRootExp {F : Type} [Field F] [NumberField F] {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) :
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
      ∀ (σ : F →ₐ[ℚ] ℂ) (a : ZMod N),
        σ ((root a).val.toMul : F) =
          Complex.exp ((↑(r σ a).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ))) := by
  obtain ⟨r,hr⟩ := rank61JointRoot root
  refine ⟨r,fun σ a => ?_⟩
  rw [hr σ ℂ a, orbit_root_coordinate]

open Q484.Upper Q484.Crystal Q484.Height.MarkedProjection Q484.FourierCut
open scoped Classical

theorem rank61JointRootColumns {F B I : Type} [Field F] [NumberField F]
    [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (β : killedBy N B ≃+ ZMod N × ZMod N) :
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
      ∀ (σ : F →ₐ[ℚ] ℂ) (β' : killedBy N B ≃+ ZMod N × ZMod N)
        (w : Col I (PairIndex I) → ZMod N),
        let w' := chosenBasisChange β β' (r σ) w
        (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
        ∀ j, σ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ))) := by
  obtain ⟨r,hr⟩ := rank61JointRootExp root
  refine ⟨r, ?_⟩
  intro σ β' w w'
  refine ⟨chosenBasisChange_base β β' (r σ) w, ?_⟩
  intro j
  unfold w'
  rw [chosenBasisChange_split]
  exact hr σ _

#print axioms rank61JointRootColumns
#print axioms rank61JointRoot
#print axioms rank61JointRootExp
end Q484.HeightFull
