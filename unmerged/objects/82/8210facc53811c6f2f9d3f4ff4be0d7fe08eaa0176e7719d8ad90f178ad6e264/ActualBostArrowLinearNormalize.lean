import Q484.HeightFull.ActualBostArrowLinearPair
import Q484.HeightFull.ActualBostArrowAddNormalize
import Q484.HeightFull.ActualBostCotangentAll
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostGlueNormalize {b : Fin F.degree → L} (hd : E.degree = 1)
    (h : Nonempty (ActualBostTranslation E F b)) :
    ∃ u : ActualArrowOver E F L, actualBostAll u b := by
  obtain ⟨u⟩ := h
  exact ⟨u.normalize hd, fun T s a => (u.normalizeKernel hd T s a).symm⟩

theorem actualBostGluePairArrow (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)
  (hd : E.degree = 1)
  (hr : ∀ j, t j ≫ F.projection = r j ≫ E.projection)
  (pair : ∀ j k, ∃ (W : Over (Spec (.of K))) (l : W ⟶ U j) (m : W ⟶ U k) (z : Γ(W.left,⊤)),
      l ≫ r j = (m ≫ r k) * (E.kernel W (fun _ => z)).toMul ∧
      l ≫ t j = (m ≫ t k) * (F.kernel W (fun n => z * (l ≫ σ j).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ U j) (c : T ⟶ U k),
        a ≫ σ j = c ≫ σ k → (a ≫ r j) ≫ E.projection = (c ≫ r k) ≫ E.projection →
        ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c)
  (cover : ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total),
      ∃ V : T.left.OpenCover.{0}, ∀ i : V.I₀, ∃ y, actualBostLocal b σ r t (actualBostInc V i ≫ s) (actualBostInc V i ≫ x) y) :
    ∃ u : ActualArrowOver E F L, actualBostAll u b :=
  actualBostGlueNormalize hd (actualBostGluePair b σ r t hd hr pair cover)

#print axioms actualBostGluePairArrow
end Q484.HeightFull
