import Q484.HeightFull.ActualBostTransferNonSplit

namespace Q484.HeightFull
open Q484.Geometry

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostCotangent (hd : E.degree = 1)
    {H : Type*} [AddCommGroup H] [Module L H] [FiniteDimensional L H]
    (dim : Module.finrank L H = 1) (x : H)
    (split : x = 0 → actualBostSection E L)
    (classes : ∀ F : VectorExtension A, ∃ y : Fin F.degree → H,
      Nonempty (ActualArrowOver E F L ≃
        {a : Fin F.degree → L // ∀ i, a i • x = y i})) :
    actualBostLineComparison E L := by
  let e : H ≃ₗ[L] L := LinearEquiv.ofFinrankEq _ _ (dim.trans (Module.finrank_self L).symm)
  refine ⟨hd, e x, fun h => split (e.injective (h.trans (map_zero e).symm)), ?_⟩
  intro F
  obtain ⟨y, ⟨f⟩⟩ := classes F
  refine ⟨fun i => e (y i), ⟨f.trans (Equiv.subtypeEquivRight ?_)⟩⟩
  intro a
  constructor
  · intro h
    funext i
    change e x * a i = e (y i)
    rw [← h i, map_smul, smul_eq_mul, mul_comm]
  · intro h i
    apply e.injective
    rw [map_smul, smul_eq_mul, mul_comm]
    exact congrFun h i

#print axioms actualBostCotangent
end Q484.HeightFull
