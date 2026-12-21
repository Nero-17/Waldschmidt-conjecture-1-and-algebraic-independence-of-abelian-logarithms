import Q484.HeightFull.ActualArrowDescendBase
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
structure ActualBostTranslation (E F : VectorExtension A) (b : Fin F.degree → L) where
  app : ∀ {T : Over (Spec (.of K))}, (T ⟶ Over.mk (fieldSpecMap K L)) →
    (T ⟶ E.total) → (T ⟶ F.total)
  natural : ∀ {T U : Over (Spec (.of K))} (a : U ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total), a ≫ app s x = app (a ≫ s) (a ≫ x)
  proj : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total), app s x ≫ F.projection = x ≫ E.projection
  shift : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total) (a : Γ(T.left,⊤)),
    app s (x * (E.kernel T (fun _ => a)).toMul) =
      app s x * (F.kernel T (fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))).toMul
end
end Q484.HeightFull
