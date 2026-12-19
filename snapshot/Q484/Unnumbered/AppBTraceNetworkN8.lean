import Q484.Unnumbered.AppBTraceEquivN8
import Q484.Unnumbered.AppBPinMultiplicityN7

namespace Q484.Unnumbered.PinsActualN7
open scoped Classical
noncomputable section

variable (D : PinsActualN7) {n d : ℕ}
  (rows : ∀ v, ControllerRows n (D.Legal v))
  (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
    (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)
  (u : Fin n → Bool)

theorem actualTraceNetworkN8 (v : D.V) [Fintype (rows v).State] :
    (∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 u a},
      network v a.val.2.2.2.1 a.val.2.2.2.2) =
      ∑ b : Fin (rows v).slots → Bool, D.pinMultiplicityN7 rows v b • network v b b := by
  refine Eq.trans ?_ (D.pinFiberSumN7 rows v (fun b => network v b b))
  refine Eq.trans ?_ (D.actualTraceSumN8 rows u v
    (fun q => network v ((rows v).tape q) ((rows v).tape q)))
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [funext a.property.2.2.2.2, funext a.property.2.2.2.1]

theorem actualTraceNetworkRawN8 [∀ v, Fintype (rows v).State] :
    (∑ v : D.V, (2 : ℝ) ^ D.weight v •
      ∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 u a},
        network v a.val.2.2.2.1 a.val.2.2.2.2) =
      (D.pairs rows network).rawPairSumN7 := by
  rw [D.pinMultiplicityRawN7 rows network]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [D.actualTraceNetworkN8 rows network u v]

end
#print axioms actualTraceNetworkRawN8
end Q484.Unnumbered.PinsActualN7
