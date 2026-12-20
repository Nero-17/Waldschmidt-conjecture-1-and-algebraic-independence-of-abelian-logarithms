import Q484.HeightFull.GoodOpenChange
import Q484.HeightFull.GoodOpenTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
open IntegralTorus
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

noncomputable abbrev goodOpenSpec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable {R K O H J : Type} [CommRing R] [CommRing K] [CommRing O] [CommRing H]
    [Algebra R K] [Algebra R O] [Algebra K H] [Algebra O H]
    (h : ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (algebraMap R O r))

include h in
theorem goodOpenSpec_comm :
    goodOpenSpec K H ≫ goodOpenSpec R K = goodOpenSpec O H ≫ goodOpenSpec R O := by
  unfold goodOpenSpec
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

include h in
theorem goodOpenScalar_comm (J : Type) :
    (torusScalar K H J).comp (torusScalar R K J) =
      (torusScalar O H J).comp (torusScalar R O J) := by
  apply torusRing_ext
  · intro r
    simp only [RingHom.comp_apply, scalar_comm, h]
  · intro j
    simp only [RingHom.comp_apply, scalar_var]

theorem goodOpenTorus_fst (R K H J : Type) [CommRing R] [CommRing K] [CommRing H]
    [Algebra R K] [Algebra K H] :
    (torusLift K H J ≫ (Over.pullback (goodOpenSpec K H)).map (torusLift R K J)).left ≫
      pullback.fst ((Over.pullback (goodOpenSpec R K)).obj (schemeTorus R J)).hom (goodOpenSpec K H) ≫
      pullback.fst (schemeTorus R J).hom (goodOpenSpec R K) =
      Spec.map (CommRingCat.ofHom ((torusScalar K H J).comp (torusScalar R K J))) := by
  have hh : ((Over.pullback (goodOpenSpec K H)).map (torusLift R K J)).left ≫
      pullback.fst ((Over.pullback (goodOpenSpec R K)).obj (schemeTorus R J)).hom (goodOpenSpec K H) =
      pullback.fst (schemeTorus K J).hom (goodOpenSpec K H) ≫ (torusLift R K J).left :=
    pullback.lift_fst _ _ _
  have hv (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
      (torusLift A B J).left ≫ pullback.fst (schemeTorus A J).hom (goodOpenSpec A B) =
        Spec.map (CommRingCat.ofHom (torusScalar A B J)) := pullback.lift_fst _ _ _
  rw [Over.comp_left, Category.assoc, ← Category.assoc
    ((Over.pullback (goodOpenSpec K H)).map (torusLift R K J)).left, hh, Category.assoc,
    hv, ← Category.assoc, hv]
  exact (Spec.map_comp (CommRingCat.ofHom (torusScalar R K J))
    (CommRingCat.ofHom (torusScalar K H J))).symm

def goodOpenTorusSquare {U V T W : Scheme.{0}} {u : U ⟶ W} {k : T ⟶ U}
    {b : V ⟶ W} {t : T ⟶ V} (h : k ≫ u = t ≫ b)
    {Dk : Over U} {Do : Over V} {A : Over W} {Dh : Over T}
    (mk : Dk ⟶ (Over.pullback u).obj A) (mo : Do ⟶ (Over.pullback b).obj A)
    (nk : Dh ⟶ (Over.pullback k).obj Dk) (no : Dh ⟶ (Over.pullback t).obj Do) : Prop :=
  nk ≫ (Over.pullback k).map mk ≫ (goodOpenChange u k b t h).hom.app A =
    no ≫ (Over.pullback t).map mo

include h in
theorem goodOpenTorus_comm (J : Type) :
    goodOpenTorusSquare (goodOpenSpec_comm h) (torusLift R K J) (torusLift R O J)
      (torusLift K H J) (torusLift O H J) := by
  unfold goodOpenTorusSquare
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [← Category.assoc, Category.assoc _ (pullback.fst _ _), Category.assoc _ (pullback.fst _ _),
        Over.comp_left, Category.assoc, goodOpenChange_fst, goodOpenTorus_fst, goodOpenTorus_fst,
        goodOpenScalar_comm h]
    · have hh : ∀ m : schemeTorus H J ⟶ (Over.pullback (goodOpenSpec O H)).obj
          ((Over.pullback (goodOpenSpec R O)).obj (schemeTorus R J)),
          (m.left ≫ pullback.fst ((Over.pullback (goodOpenSpec R O)).obj
            (schemeTorus R J)).hom (goodOpenSpec O H)) ≫
          pullback.snd (schemeTorus R J).hom (goodOpenSpec R O) =
            (schemeTorus H J).hom ≫ goodOpenSpec O H := by
        intro m
        rw [Category.assoc]
        change m.left ≫ pullback.fst _ _ ≫ ((Over.pullback (goodOpenSpec R O)).obj
          (schemeTorus R J)).hom = _
        rw [pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ goodOpenSpec O H) (Over.w m)
      exact (hh _).trans (hh _).symm
  · exact (Over.w _).trans (Over.w _).symm

end Q484.Height

