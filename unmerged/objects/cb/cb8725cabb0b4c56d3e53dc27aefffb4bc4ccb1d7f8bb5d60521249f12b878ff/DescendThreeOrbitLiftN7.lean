import Q484.CrystalFull.DescendThreeAllN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
theorem descendThreeOrbitLiftN7
    {G H D : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup D]
    (f : G →+ D) (g : H →+ D) (R T : G) (R' T' : H)
    (hr : f R = g R') (ht : f T = g T')
    (N : ℕ) (rt : N • R = 0) (tt : N • T = 0)
    (rt' : N • R' = 0) (tt' : N • T' = 0) :
    ∀ j : ℕ, f (R + j • T) = g (R' + j • T') ∧
      N • (R + j • T) = 0 ∧ N • (R' + j • T') = 0 := by
  intro j
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_add, map_nsmul, map_nsmul, hr, ht]
  · rw [smul_add, rt, smul_comm N j T, tt, smul_zero, zero_add]
  · rw [smul_add, rt', smul_comm N j T', tt', smul_zero, zero_add]
#print axioms descendThreeOrbitLiftN7
end Q484.ChartPhysical
