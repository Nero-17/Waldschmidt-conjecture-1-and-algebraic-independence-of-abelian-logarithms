import Q484.Unnumbered.AppBOriginalZ23
import Q484.Unnumbered.AppBOriginalF23

namespace Q484.Unnumbered
open scoped Classical

theorem ControllerMachineN6.machinePair23 {n d k m : ℕ}
    {Z F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℝ}
    (M : ControllerMachineN6 n d Z F) (D : PinsActualN7)
    (rows : ∀ v, ControllerRows n (D.Legal v))
    [∀ v, Fintype (rows v).State]
    (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
      (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)
    (same : M.plan (controllerPadN6 M.code) = D.plan rows network)
    (hk : k ≤ m) (encode : Option D.V → Fin k → Bool)
    (inj : Function.Injective encode) :
    Z (controllerPadN6 M.code) =
      (∑ s, selectorWeightN7 (decodeCanonicalN7 (fixedSelectorN7 hk ∘ encode))
        ((D.plan rows network).finiteOutputN7 (controllerPadN6 M.code)) s) ∧
    F (controllerPadN6 M.code) =
      ∑ v : D.V, (2 : ℝ) ^ D.weight v •
        ∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 (controllerPadN6 M.code) a},
          network v a.val.2.2.2.1 a.val.2.2.2.2 := by
  refine ⟨M.originalZ23 D rows network same hk encode inj, ?_⟩
  have hf := M.terms (controllerPadN6 M.code)
  rw [same] at hf
  exact hf.trans (((D.pairs rows network).rawPairSum_eqN7.trans
    (D.pairs rows network).terms).symm.trans
      (D.actualTraceNetworkRawN8 rows network (controllerPadN6 M.code)).symm)

#print axioms ControllerMachineN6.machinePair23
end Q484.Unnumbered
