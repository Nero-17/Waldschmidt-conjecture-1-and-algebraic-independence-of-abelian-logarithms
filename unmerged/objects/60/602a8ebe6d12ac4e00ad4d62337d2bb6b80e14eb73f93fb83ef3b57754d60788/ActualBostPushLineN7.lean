import Q484.HeightFull.ActualBostUniqueCoeffN7
import Q484.HeightFull.ActualBostLineRelationN7
import Q484.HeightFull.ActualBostPushN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostPushLineN7 {V : Type} [AddCommGroup V] [Module L V]
    (hd : E.degree = 1) (coord : V ≃ₗ[L] L) (c : V)
    (zero : c = 0 → actualBostSection E L)
    (classes : ∀ F : VectorExtension A, ∃ w : Fin F.degree → V,
      (∀ (f : ActualArrowOver E F L) a, actualBostAll f a → ∀ j, a j • c = w j) ∧
      ∀ a : Fin F.degree → L, (∀ j, a j • c = w j) →
        ∃ (P : VectorExtension A) (e : Fin F.degree ≃ Fin P.degree)
          (u : ActualArrowOver E P L) (i : ActualArrowOver P F L),
          actualBostAll u (a ∘ e.symm) ∧
          ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
            (d : Fin P.degree → Γ(T.left,⊤)),
            F.kernel T (d ∘ e) = Additive.ofMul (i.app s (P.kernel T d).toMul)) :
    actualBostLineComparison E L := by
  refine actualBostLineRelationN7 E L hd coord c zero ?_
  intro F
  obtain ⟨w,forward,push⟩ := classes F
  refine ⟨w,fun f => actualBostUniqueCoeffN7 f,?_⟩
  intro a
  constructor
  · rintro ⟨f,hf⟩
    exact forward f a hf
  · intro h
    obtain ⟨P,e,u,i,hu,hi⟩ := push a h
    have ha : (a ∘ e.symm) ∘ e = a := by
      funext j
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hw := (actualBostPushN7 hd e (a ∘ e.symm) u hu i hi).exists
    rw [ha] at hw
    exact hw

#print axioms actualBostPushLineN7
end Q484.HeightFull
