import Q484.Refs25.TorsionProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem fwProductPow_points_iff (N : ℕ)
    (x b : Over.mk s ⟶ incidencePower (Fin k) A.variety) :
    fwProductPow A s k N x = fwProductPow A s k N b ↔
      ∀ i, fwProductEquiv A s k x i ^ N = fwProductEquiv A s k b i ^ N := by
  unfold fwProductPow
  rw [(fwProductEquiv A s k).symm.injective.eq_iff]
  exact funext_iff

theorem fwProductPow_exceptional_fiber (N : ℕ) (h : k = 0 ∨ N = 1)
    (b : Over.mk s ⟶ incidencePower (Fin k) A.variety) :
    {x | fwProductPow A s k N x = fwProductPow A s k N b} = ({b} : Set _) := by
  ext x
  change fwProductPow A s k N x = fwProductPow A s k N b ↔ x = b
  refine ⟨fun hx => (fwProductEquiv A s k).injective (funext fun i => ?_), by
    rintro rfl
    rfl⟩
  rcases h with hk | hN
  · exact False.elim (Nat.not_lt_zero i.val (hk ▸ i.isLt))
  · simpa only [hN, pow_one] using (fwProductPow_points_iff A s k N x b).mp hx i

end Q484.Local
