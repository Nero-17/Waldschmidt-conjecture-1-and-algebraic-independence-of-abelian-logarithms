import Q484.HeightFull.ActualBostPushLineN7
import Q484.HeightFull.ActualBostZeroArrowN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Hom from a single geometric universal extension, in a basis of its line kernel.
The kernel component of postcomposition is tested on the universal kernel generator. -/
theorem actualBostCommonPushN7 (hd : E.degree = 1)
    (Hom : VectorExtension A → Type*)
    (q : ∀ F, Hom F) (unique : ∀ F (g : Hom F), g = q F)
    (value : ∀ F : VectorExtension A, Hom F → Fin F.degree → L)
    (c : L) (hc : ∀ j, value E (q E) j = c)
    (post : ∀ F : VectorExtension A, ActualArrowOver E F L → Hom F)
    (postKernel : ∀ (F : VectorExtension A) (f : ActualArrowOver E F L) a,
      actualBostAll f a → ∀ j, value F (post F f) j = a j * c)
    (pushout : ∀ (F : VectorExtension A) (g : Hom F) (a : Fin F.degree → L),
      (∀ j, a j * c = value F g j) →
      ∃ f : ActualArrowOver E F L, post F f = g ∧ actualBostAll f a) :
    actualBostLineComparison E L := by
  have zero : c = 0 → actualBostSection E L := by
    intro h
    obtain ⟨f,_,hf⟩ := pushout E (q E) 0 (by
      intro j
      rw [hc,h,mul_zero])
    exact actualBostZeroArrowN7 hd f hf
  refine actualBostLineRelationN7 E L hd (LinearEquiv.refl L L) c zero ?_
  intro F
  refine ⟨value F (q F),fun f => actualBostUniqueCoeffN7 f,?_⟩
  intro a
  constructor
  · rintro ⟨f,hf⟩ j
    change a j * c = value F (q F) j
    rw [← postKernel F f a hf j,unique F (post F f)]
  · intro h
    obtain ⟨f,_,hf⟩ := pushout F (q F) a h
    exact ⟨f,hf⟩

#print axioms actualBostCommonPushN7
end Q484.HeightFull
