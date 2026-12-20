import Q484.HeightFull.ActualBostGeomEquivN7
import Q484.HeightFull.ActualBostGeomSameN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]

theorem actualBostGeomUniqueN7 (E : VectorExtension A) (hd : E.degree = 1)
    (U : VectorExtension (actualBostGeomBaseN7 A L)) (hu : U.degree = 1)
    (q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 U F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 U F), g = q F)
    (pushout : ∀ (F : VectorExtension A) (a : Fin F.degree → L),
      (∀ j, a j * actualBostGeomValueN7 (actualBostToTestsN7 (q E)) ⟨0,by omega⟩ =
        actualBostGeomValueN7 (actualBostToTestsN7 (q F)) j) →
      ∃ f : ActualArrowOver E F L, actualBostAll f a) :
    actualBostLineComparison E L := by
  have uniq (F : VectorExtension A) (g : ActualBostTestArrowN7 U F) :
      g = actualBostToTestsN7 (q F) := by
    let e : ActualBostGeometricArrowN7 U F ≃ ActualBostTestArrowN7 U F := actualBostGeomEquivN7
    exact (e.apply_symm_apply g).symm.trans (congrArg e (unique F (e.symm g)))
  refine actualBostGeomSameN7 E hd U hu (fun F => actualBostToTestsN7 (q F)) uniq ?_
  intro F g a h
  rw [uniq F g] at h
  obtain ⟨f,hf⟩ := pushout F a h
  exact ⟨f,(uniq F _).trans (uniq F g).symm,hf⟩

#print axioms actualBostGeomUniqueN7
end Q484.HeightFull
