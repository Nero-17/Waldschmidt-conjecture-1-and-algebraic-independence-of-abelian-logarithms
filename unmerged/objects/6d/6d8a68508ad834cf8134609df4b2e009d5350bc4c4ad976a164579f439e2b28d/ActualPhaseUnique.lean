import Q484.MixedFull.MixedGaloisWave
namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Geometry Q484.General Q484.FourierCut
open scoped Classical Matrix Fin.CommRing
theorem physical_action_unique {A Z : Type} [Fintype A] [DecidableEq A] {l N : ℕ} [NeZero N]
    (ιe : Fin l ≃ Letter A) (b : A → ZMod N) (label : (A → ZMod N) → Z)
    (hi : Function.Injective label) (act : Z → Z)
    (a₁ a₂ : (Matrix (Fin l) (Fin l) (ZMod N))ˣ)
    (h : ∀ a ∈ ({a₁,a₂} : Set (Matrix (Fin l) (Fin l) (ZMod N))ˣ),
      ∃ π : Equiv.Perm (A → ZMod N),
        (∀ v, label (π v) = act (label v)) ∧
        ∀ y : Multiplicative (Fin l → ZMod N),
          fullGridEquiv _ N (torusCenterPerm π (markAddEquiv b (mixedOrder ιe N y))) ∘ ιe =
            residuePoint (a.val.mulVec y.toAdd)) : a₁ = a₂ := by
  obtain ⟨p,hp,h₁⟩ := h a₁ (by simp)
  obtain ⟨q,hq,h₂⟩ := h a₂ (by simp)
  have he : p = q := Equiv.ext fun v => hi ((hp v).trans (hq v).symm)
  subst q
  have hmul (x : Fin l → ZMod N) : a₁.val.mulVec x = a₂.val.mulVec x :=
    (mixedResidue l N).injective ((h₁ (Multiplicative.ofAdd x)).symm.trans (h₂ (Multiplicative.ofAdd x)))
  apply Units.ext
  ext i j
  simpa using congrFun (hmul (Pi.single j 1)) i
#print axioms physical_action_unique
end Q484.Mixed
