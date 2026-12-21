import Q484.SignedFull.SingleTowerPricedPhysical83
import Q484.HeightFull.ChosenRootAction

namespace Q484.CompareFull.Split
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.Readout
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra L F]
    {N d : ℕ} [NeZero N]
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem singlePaidRoots30 (τ : F →ₐ[ℚ] ℂ)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (ζ : F) (χ : Y → Y →* Fˣ) (changeRoot : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hz : ((root ((changeRoot τ).symm 1)).val.toMul : F) = ζ)
    (hr : ∀ (σ : F →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : F) =
      Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ))))
    (g : F ≃ₐ[L] F) (σ : F →ₐ[ℚ] ℂ) (hσ : ∀ a, σ a = τ (g a)) :
    (∀ t, changeRoot σ t = changeRoot τ (chosenRootAction root g t)) ∧
    g ζ = ((root (chosenRootAction root g ((changeRoot τ).symm 1))).val.toMul : F) ∧
    ∀ x y, σ (χ x y : F) =
      Complex.exp ((↑(changeRoot σ ((changeRoot τ).symm 1)).val : ℂ) *
        (2 * Real.pi * Complex.I / (N:ℂ))) ^ (dotProduct x.toAdd y.toAdd).val := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    apply (changeRoot τ).symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply root.injective
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    apply τ.injective
    change τ ((root ((changeRoot τ).symm (changeRoot σ t))).val.toMul : F) =
      τ ((root (chosenRootAction root g t)).val.toMul : F)
    rw [hr τ, AddEquiv.apply_symm_apply, ← chosenRootAction_spec root g t, ← hσ, hr σ]
  · rw [← hz, chosenRootAction_spec]
  · intro x y
    rw [hv, map_pow, ← hz, hr]

#print axioms singlePaidRoots30
end Q484.CompareFull.Split
