import Q484.HeightFull.ActualBostPushLineN7
import Q484.HeightFull.ActualBostZeroArrowN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostPushZeroN7 {V : Type} [AddCommGroup V] [Module L V]
    (hd : E.degree = 1) (coord : V ≃ₗ[L] L) (c : V)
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
  refine actualBostPushLineN7 E L hd coord c ?_ classes
  intro hc
  let idE : ActualArrowOver E E L := {
    app := fun _ x => x
    natural := by intros; rfl
    mul := by intros; rfl
    proj := by intros; rfl }
  obtain ⟨w,forward,push⟩ := classes E
  obtain ⟨b,hb⟩ := (actualBostUniqueCoeffN7 idE).exists
  have hz : ∀ j, (0 : Fin E.degree → L) j • c = w j := by
    intro j
    rw [← forward idE b hb j,hc,smul_zero,smul_zero]
  obtain ⟨P,e,u,i,hu,hi⟩ := push 0 hz
  obtain ⟨f,hf⟩ := (actualBostPushN7 hd e ((0 : Fin E.degree → L) ∘ e.symm) u hu i hi).exists
  exact actualBostZeroArrowN7 hd f hf

#print axioms actualBostPushZeroN7
end Q484.HeightFull
