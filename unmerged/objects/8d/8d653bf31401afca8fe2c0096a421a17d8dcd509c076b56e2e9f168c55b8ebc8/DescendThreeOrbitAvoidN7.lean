import Q484.CrystalFull.DescendThreeAllN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
theorem descendThreeOrbitAvoidN7
    {G H D : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup D]
    (f : G →+ D) (g : H →+ D) (R T : G) (R' T' : H)
    (hr : f R = g R') (ht : f T = g T')
    (inj : Function.Injective f)
    (out : ∀ j : ℕ, R + j • T ≠ 0 ∧ R + j • T ≠ T ∧ R + j • T ≠ -T) :
    ∀ j : ℕ, R' + j • T' ≠ 0 ∧ R' + j • T' ≠ T' ∧ R' + j • T' ≠ -T' := by
  intro j
  have h : f (R + j • T) = g (R' + j • T') := by
    rw [map_add, map_nsmul, hr, ht, map_add, map_nsmul]
  refine ⟨fun e => (out j).1 (inj ?_), fun e => (out j).2.1 (inj ?_),
    fun e => (out j).2.2 (inj ?_)⟩
  · rw [h, e, map_zero, map_zero]
  · rw [h, e, ht]
  · rw [h, e, map_neg, map_neg, ht]
#print axioms descendThreeOrbitAvoidN7
end Q484.ChartPhysical
