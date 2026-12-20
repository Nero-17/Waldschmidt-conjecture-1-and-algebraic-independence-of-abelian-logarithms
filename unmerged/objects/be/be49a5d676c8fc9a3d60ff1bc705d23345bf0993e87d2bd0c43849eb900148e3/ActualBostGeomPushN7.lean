import Q484.HeightFull.ActualBostGeomHomN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {B : AbelianVariety L}
  [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostGeomPushN7 (E : VectorExtension A) (hd : E.degree = 1)
    (U : VectorExtension B) (hu : U.degree = 1)
    (base : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
      (actualBostTestN7 s ⟶ B.variety) →* (T ⟶ A.variety))
    (q : ∀ F : VectorExtension A, ActualBostGeomHomN7 U (@base) F)
    (unique : ∀ F (g : ActualBostGeomHomN7 U (@base) F), g = q F)
    (pushout : ∀ (F : VectorExtension A) (g : ActualBostGeomHomN7 U (@base) F)
      (a : Fin F.degree → L),
      (∀ j, a j * actualBostGeomValueN7 (q E) ⟨0,by omega⟩ = actualBostGeomValueN7 g j) →
      ∃ f : ActualArrowOver E F L, actualBostGeomPostN7 (q E) f = g ∧ actualBostAll f a) :
    actualBostLineComparison E L := by
  exact actualBostGeneratorN7 E L hd (fun F => ActualBostGeomHomN7 U (@base) F)
    q unique (fun _ g => actualBostGeomValueN7 g) (fun _ g => actualBostGeomEvalN7 g)
    (fun _ g => Classical.choose_spec (actualBostGeomCoordsN7 g))
    (fun _ f => actualBostGeomPostN7 (q E) f) (fun _ _ => rfl) pushout

#print axioms actualBostGeomPushN7
end Q484.HeightFull
