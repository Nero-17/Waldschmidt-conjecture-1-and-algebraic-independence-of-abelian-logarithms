import Q484.HeightFull.ActualBostLineN7
import Q484.HeightFull.ActualBostPushN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]
theorem actualBostLineRelationN7 {V : Type} [AddCommGroup V] [Module L V]
    (hd : E.degree = 1) (coord : V ≃ₗ[L] L) (c : V)
    (zero : c = 0 → actualBostSection E L)
    (classes : ∀ F : VectorExtension A, ∃ (w : Fin F.degree → V),
      (∀ f : ActualArrowOver E F L, ∃! a, actualBostAll f a) ∧
      ∀ a, (∃ f : ActualArrowOver E F L, actualBostAll f a) ↔ ∀ i, a i • c = w i) :
    actualBostLineComparison E L := by
  classical
  refine actualBostLineN7 E L hd coord c zero ?_
  intro F
  obtain ⟨w,total,im⟩ := classes F
  let k := fun f => Classical.choose (total f).exists
  have hk (f) : actualBostAll f (k f) := Classical.choose_spec (total f).exists
  refine ⟨w,k,?_,?_⟩
  · intro f g h
    exact actualBostArrowLinearRigid E hd F f g (k g) (h ▸ hk f) (hk g)
  · intro a
    rw [← im a]
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨f,hk f⟩
    · rintro ⟨f,h⟩
      exact ⟨f,(total f).unique (hk f) h⟩
#print axioms actualBostLineRelationN7
end Q484.HeightFull
