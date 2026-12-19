import Q484.Unnumbered.AppBPinsActualN7
import Q484.Unnumbered.ControllerSelectorN7
import Q484.Unnumbered.AppBMachineN6
import Q484.Unnumbered.ControllerConfigurationN7

namespace Q484.Unnumbered
open scoped Classical

theorem ControllerMachineN6.originalZ23 {n d k m : ℕ}
    {Z F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℝ}
    (M : ControllerMachineN6 n d Z F) (D : PinsActualN7)
    (rows : ∀ v, ControllerRows n (D.Legal v))
    (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
      (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)
    (same : M.plan (controllerPadN6 M.code) = D.plan rows network)
    (hk : k ≤ m) (encode : Option D.V → Fin k → Bool)
    (inj : Function.Injective encode) :
    Z (controllerPadN6 M.code) =
      ∑ s, selectorWeightN7 (decodeCanonicalN7 (fixedSelectorN7 hk ∘ encode))
        ((D.plan rows network).finiteOutputN7 (controllerPadN6 M.code)) s := by
  have hz := M.execute (controllerPadN6 M.code) (fun _ => rfl) M.adviceFits
    (M.auxiliary _) (M.time _)
  rw [controllerCopyN6_done, same, ← (D.plan rows network).finiteOutput_eqN7 (controllerPadN6 M.code)] at hz
  refine hz.trans ?_
  symm
  apply selectorSumN7
  intro t
  have hi := (fixedSelectorN7_injective hk).comp inj
  exact ⟨_, (decodeCanonical_iffN7 _ hi _ t).mpr rfl,
    fun b hb => ((decodeCanonical_iffN7 _ hi b t).mp hb).symm⟩

#print axioms ControllerMachineN6.originalZ23

end Q484.Unnumbered
