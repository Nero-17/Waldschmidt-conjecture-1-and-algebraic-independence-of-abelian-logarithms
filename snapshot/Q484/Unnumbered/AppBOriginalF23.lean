import Q484.Unnumbered.AppBTraceNetworkN8

namespace Q484.Unnumbered.PinsActualN7
open scoped Classical
noncomputable section

variable (D : PinsActualN7) {n d : ℕ}
  (rows : ∀ v, ControllerRows n (D.Legal v))
  (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
    (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)

/-- Sum the original selector and descriptor before grouping by requested exponent. -/
def originalF23 : Matrix (Fin d) (Fin d) ℝ :=
  ∑ q : D.Selector × D.Descriptor, ∑ v : D.V,
    if D.accepted q.1 q.2 ∧ D.old q.1 + D.shift q.2 = D.requested v then
      (2 : ℝ) ^ D.weight v • network v (D.pins rows v q.1 q.2)
        (D.pins rows v q.1 q.2) else 0

theorem originalFRaw23 :
    D.originalF23 rows network = (D.pairs rows network).rawPairSumN7 := rfl

theorem originalFAccepted23 [∀ v, Fintype (rows v).State] (u : Fin n → Bool) :
    D.originalF23 rows network =
      ∑ v : D.V, (2 : ℝ) ^ D.weight v •
        ∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 u a},
          network v a.val.2.2.2.1 a.val.2.2.2.2 :=
  (D.originalFRaw23 rows network).trans (D.actualTraceNetworkRawN8 rows network u).symm

end
#print axioms originalFRaw23
#print axioms originalFAccepted23
end Q484.Unnumbered.PinsActualN7
