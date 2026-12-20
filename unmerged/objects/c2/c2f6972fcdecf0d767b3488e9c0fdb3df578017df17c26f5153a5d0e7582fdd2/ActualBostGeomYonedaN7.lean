import Q484.HeightFull.ActualBostGeomHomN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {B : AbelianVariety L}
  {U : VectorExtension B} {F : VectorExtension A}
  {base : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
    (actualBostTestN7 s ⟶ B.variety) →* (T ⟶ A.variety)}

def actualBostGeomSourceN7 (K : Type) [Field K] [Algebra K L] (U : VectorExtension B) :
    Over (Spec (.of K)) := Over.mk (U.total.hom ≫ fieldSpecMap K L)

def actualBostGeomStructureN7 (K : Type) [Field K] [Algebra K L] (U : VectorExtension B) :
    actualBostGeomSourceN7 K U ⟶ Over.mk (fieldSpecMap K L) :=
  Over.homMk U.total.hom rfl

def actualBostGeomYonedaN7 (q : ActualBostGeomHomN7 U (@base) F) :
    actualBostGeomSourceN7 K U ⟶ F.total :=
  q.app (actualBostGeomStructureN7 K U) (Over.homMk (𝟙 U.total.left) (Category.id_comp _))

variable {T : Over (Spec (.of K))}
def actualBostGeomLiftN7 (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : actualBostTestN7 s ⟶ U.total) : T ⟶ actualBostGeomSourceN7 K U :=
  Over.homMk x.left (by
    change x.left ≫ U.total.hom ≫ fieldSpecMap K L = T.hom
    rw [← Category.assoc,Over.w]
    exact Over.w s)

theorem actualBostGeomAppCongrN7 (q : ActualBostGeomHomN7 U (@base) F)
    {s t : T ⟶ Over.mk (fieldSpecMap K L)} (h : s = t)
    (x : actualBostTestN7 s ⟶ U.total) (y : actualBostTestN7 t ⟶ U.total)
    (hx : x.left = y.left) : q.app s x = q.app t y := by
  subst t
  exact congrArg (q.app s) (Over.OverMorphism.ext hx)

theorem actualBostGeomYonedaAppN7 (q : ActualBostGeomHomN7 U (@base) F)
    (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : actualBostTestN7 s ⟶ U.total) :
    actualBostGeomLiftN7 s x ≫ actualBostGeomYonedaN7 q = q.app s x := by
  unfold actualBostGeomYonedaN7
  rw [q.natural]
  apply actualBostGeomAppCongrN7 q (show actualBostGeomLiftN7 s x ≫
    actualBostGeomStructureN7 K U = s from Over.OverMorphism.ext (Over.w x))
  exact Category.comp_id x.left

theorem actualBostGeomYonedaInjectiveN7 :
    Function.Injective (actualBostGeomYonedaN7 (U:=U) (base:=@base) (F:=F)) := by
  intro q r h
  have ha : @q.app = @r.app := by
    funext T s x
    rw [← actualBostGeomYonedaAppN7 q s x,← actualBostGeomYonedaAppN7 r s x,h]
  cases q
  cases r
  simp only at ha
  cases ha
  rfl

#print axioms actualBostGeomYonedaInjectiveN7
end
end Q484.HeightFull
