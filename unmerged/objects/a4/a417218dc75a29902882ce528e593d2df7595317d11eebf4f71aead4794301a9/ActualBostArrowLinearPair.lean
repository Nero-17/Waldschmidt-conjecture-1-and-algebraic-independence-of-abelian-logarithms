import Q484.HeightFull.ActualBostArrowLinearTranslate
import Q484.HeightFull.ActualBostArrowShift
import Q484.HeightFull.ActualBostCotangentPair
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

theorem actualBostGluePair (b : Fin F.degree → L)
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
    Nonempty (ActualBostTranslation E F b) := by
  apply actualBostGlueTranslate (fun {_} => actualBostLocal b σ r t) _ _ cover b _ _
  · intro T D s x y h f
    exact actualBostLocalPull b σ r t s x y h f
  · intro T s x y w hy hw
    exact actualBostCotangentPair b σ r t hd pair s x y w hy hw
  · intro T s x y h
    exact actualBostLocal_proj hr h
  · intro T s x y h a
    exact actualBostLocal_shift h a
#print axioms actualBostGluePair
end Q484.HeightFull
