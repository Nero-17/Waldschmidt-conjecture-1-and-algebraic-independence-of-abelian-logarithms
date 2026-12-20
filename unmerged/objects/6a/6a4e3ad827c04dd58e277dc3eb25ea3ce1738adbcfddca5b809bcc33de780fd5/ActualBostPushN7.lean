import Q484.HeightFull.ActualBostCotangentActual
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E P F : VectorExtension A}
def actualBostPushCompN7 (u : ActualArrowOver E P L) (i : ActualArrowOver P F L) :
    ActualArrowOver E F L where
  app s x := i.app s (u.app s x)
  natural a s x := by rw [i.natural, u.natural]
  mul s x y := by rw [u.mul, i.mul]
  proj s x := by rw [i.proj, u.proj]
variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
theorem actualBostPushN7 (hd : E.degree = 1) (e : Fin F.degree ≃ Fin P.degree)
    (b : Fin P.degree → L) (u : ActualArrowOver E P L) (hu : actualBostAll u b)
    (i : ActualArrowOver P F L)
    (kernel : ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
      (d : Fin P.degree → Γ(T.left,⊤)),
      F.kernel T (d ∘ e) = Additive.ofMul (i.app s (P.kernel T d).toMul)) :
    ∃! w : ActualArrowOver E F L, actualBostAll w (b ∘ e) := by
  have h : actualBostAll (actualBostPushCompN7 u i) (b ∘ e) := by
    intro T s z
    exact (kernel T s (fun j => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b j)))).trans
      (congrArg (fun a : Additive (T ⟶ P.total) => Additive.ofMul (i.app s a.toMul)) (hu T s z))
  exact ⟨_,h,fun w hw => actualBostArrowLinearRigid E hd F w _ (b ∘ e) hw h⟩
#print axioms actualBostPushN7
end Q484.HeightFull
