import Q484.CrystalFull.TransportMixedRead
import Mathlib.RingTheory.DividedPowerAlgebra.Init
namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra
noncomputable section
variable {U : Type*} [CommRing U]

theorem transportFreeShift
    (δ : Derivation U (DividedPowerAlgebra U U) (DividedPowerAlgebra U U))
    (hδ : ∀ n, δ (dp U (n+1) (1:U)) = dp U n (1:U))
    (e : DividedPowerAlgebra U U ≃ₗ[U] (ℕ →₀ U))
    (he : ∀ m, e (dp U m (1:U)) = Finsupp.single m 1)
    (x : DividedPowerAlgebra U U) :
    pdDiff (e x) = e (δ x) := by
  have hinv (m : ℕ) : e.symm (Finsupp.single m 1) = dp U m (1:U) := by
    rw [← he,e.symm_apply_apply]
  have h : (pdDiff : (ℕ →₀ U) →ₗ[U] (ℕ →₀ U)) =
      e.toLinearMap.comp (δ.toLinearMap.comp e.symm.toLinearMap) := by
    ext m j
    change pdDiff (Finsupp.single m (1:U)) j = e (δ (e.symm (Finsupp.single m 1))) j
    rw [hinv,pdDiff_apply]
    cases m with
    | zero => simp [Finsupp.single_apply,DividedPowerAlgebra.dp_zero]
    | succ m => rw [hδ,he]; simp [Finsupp.single_apply]
  rw [h]
  change e (δ (e.symm (e x))) = _
  rw [e.symm_apply_apply]

#print axioms transportFreeShift
end
end Q484.CrystalFull
