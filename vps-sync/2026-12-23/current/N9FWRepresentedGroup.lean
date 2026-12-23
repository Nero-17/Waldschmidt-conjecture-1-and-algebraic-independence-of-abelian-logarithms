import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Opposite
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

abbrev fwRepresentedBase := Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)

def fwTupleFunctor : (Over (Spec (.of L)))ᵒᵖ ⥤ GrpCat.{0} where
  obj T := GrpCat.of (Fin k → ((Over.map s).obj T.unop ⟶ A.variety))
  map {T U} f := GrpCat.ofHom
    { toFun := fun x i => (Over.map s).map f.unop ≫ x i
      map_one' := by
        funext i
        exact ((yonedaGrpObj A.variety).map ((Over.map s).map f.unop).op).hom.map_one
      map_mul' := by
        intro x y
        funext i
        exact ((yonedaGrpObj A.variety).map ((Over.map s).map f.unop).op).hom.map_mul (x i) (y i) }
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    funext i
    change (Over.map s).map (𝟙 T.unop) ≫ x i = x i
    rw [(Over.map s).map_id, Category.id_comp]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    funext i
    change (Over.map s).map (g.unop ≫ f.unop) ≫ x i =
      (Over.map s).map g.unop ≫ (Over.map s).map f.unop ≫ x i
    rw [Functor.map_comp, Category.assoc]

def fwTestEquiv (T : Over (Spec (.of L))) :
    (T ⟶ fwRepresentedBase A s k) ≃ (Fin k → ((Over.map s).obj T ⟶ A.variety)) :=
  ((Over.mapPullbackAdj s).homEquiv T (incidencePower (Fin k) A.variety)).symm.trans
    { toFun := fun x i => x ≫ Pi.π (fun _ : Fin k => A.variety) i
      invFun := fun x => Pi.lift x
      left_inv := by
        intro x
        apply Pi.hom_ext
        intro i
        rw [Pi.lift_comp_π]
      right_inv := by
        intro x
        funext i
        exact Pi.lift_comp_π x i }

theorem fwTestEquiv_left (T : Over (Spec (.of L))) (x : T ⟶ fwRepresentedBase A s k)
    (i : Fin k) :
    (fwTestEquiv A s k T x i).left = (x.left ≫ pullback.fst
      (incidencePower (Fin k) A.variety).hom s) ≫ (Pi.π (fun _ : Fin k => A.variety) i).left := rfl

def fwTupleRep : (fwTupleFunctor A s k ⋙ forget _).RepresentableBy (fwRepresentedBase A s k) where
  homEquiv := fwTestEquiv A s k _
  homEquiv_comp := by
    intro T U f x
    funext i
    change fwTestEquiv A s k T (f ≫ x) i =
      (Over.map s).map f ≫ fwTestEquiv A s k U x i
    apply Over.OverMorphism.ext
    rw [fwTestEquiv_left]
    change ((f.left ≫ x.left) ≫ _) ≫ _ = f.left ≫ (fwTestEquiv A s k U x i).left
    rw [fwTestEquiv_left]
    simp only [Category.assoc]

@[instance_reducible] def fwRepresentedGroup : GrpObj (fwRepresentedBase A s k) :=
  GrpObj.ofRepresentableBy _ _ (fwTupleRep A s k)


def fwPreservesGroup {X Y : Type*} (G : Group X) [Group Y] (e : X ≃ Y) : Prop :=
  letI := G
  Function.Bijective e ∧ e 1 = 1 ∧
    (∀ x y, e (x * y) = e x * e y) ∧ ∀ x, e x⁻¹ = (e x)⁻¹

theorem fwTestGroupLaws (T : Over (Spec (.of L))) :
    letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
    fwPreservesGroup (CategoryTheory.Hom.group (X := T) (G := fwRepresentedBase A s k))
      (fwTestEquiv A s k T) := by
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : Group (T ⟶ fwRepresentedBase A s k) := CategoryTheory.Hom.group (X := T) (G := fwRepresentedBase A s k)
  let e := (yonedaGrpObjIsoOfRepresentableBy _ _ (fwTupleRep A s k)).hom.app (op T)
  exact ⟨(fwTestEquiv A s k T).bijective, e.hom.map_one, e.hom.map_mul, map_inv e.hom⟩

theorem fwRepresentedComm :
    letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
    IsCommMonObj (fwRepresentedBase A s k) := by
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro T
  refine ⟨⟨?_⟩⟩
  intro x y
  apply (fwTestEquiv A s k T).injective
  have hm := (fwTestGroupLaws A s k T).2.2.1
  rw [hm, hm, mul_comm]
end
end Q484.Local
