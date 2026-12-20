import Q484.TangentBase.Group
import Q484.JointCrystal.Entry75JinBaerPic
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Mixed
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]
    {Y T B : Over (Spec (.of K))} [GrpObj B]
local notation "F" => Over.pullback (fieldSpecMap K L)

theorem jinReadKernel (r : Y ⟶ B) (j : T ⟶ Y)
    (sq : IsPullback j (terminal.from T) r (1 : ⊤_ _ ⟶ B)) :
    Mono ((F).map j) ∧
      ∀ W (z : W ⟶ ambientBase Y L), z ≫ (F).map r = 1 → ∃ w, w ≫ (F).map j = z := by
  haveI : Mono j := ⟨fun f g h => sq.hom_ext h (Subsingleton.elim _ _)⟩
  refine ⟨inferInstance,?_⟩
  intro W z hz
  have S := (F).map_isPullback sq
  let t := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv W (⊤_ _) (terminal.from _)
  have h : z ≫ (F).map r = t ≫ (F).map (1 : ⊤_ _ ⟶ B) := by
    rw [hz,Functor.map_one,MonObj.comp_one]
  exact ⟨S.lift z t h,S.lift_fst z t h⟩

theorem jinReadTorusAffine (K : Type) [Field K] [Algebra K L] :
    IsAffine (ambientBase (schemeTorus K Unit) L).left := by
  letI : IsAffine (schemeTorus K Unit).left := by
    change IsAffine (Spec (.of (torusRing K Unit)))
    infer_instance
  exact inferInstanceAs (IsAffine (pullback (schemeTorus K Unit).hom (fieldSpecMap K L)))

#print axioms jinReadKernel
#print axioms jinReadTorusAffine
end
end Q484.JointCrystal
