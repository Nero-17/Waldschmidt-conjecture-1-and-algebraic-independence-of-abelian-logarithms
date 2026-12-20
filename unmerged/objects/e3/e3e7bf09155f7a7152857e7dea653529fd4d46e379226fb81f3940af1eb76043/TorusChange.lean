import Q484.HeightFull.IntegralTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height.IntegralTorus

variable (R H L J : Type) [CommRing R] [CommRing H] [CommRing L]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def unitPoint [Algebra R L] (z : J → Additive Lˣ) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R L))) ⟶ schemeTorus R J :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (torusPoint (K := R) (fun j => (z j).toMul)).toRingHom)) (by
    let φ := torusPoint (K := R) (fun j => (z j).toMul)
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes)))

def torusScalar [Algebra R H] : torusRing R J →+* torusRing H J :=
  let _ : Algebra R (torusRing H J) :=
    ((algebraMap H (torusRing H J)).comp (algebraMap R H)).toAlgebra
  (torusPoint (K := R) (torusCoordinates (AlgHom.id H (torusRing H J)))).toRingHom

theorem scalar_var [Algebra R H] (p : J × Bool) :
    torusScalar R H J (torusVariable p) = torusVariable p := by
  let _ : Algebra R (torusRing H J) :=
    ((algebraMap H (torusRing H J)).comp (algebraMap R H)).toAlgebra
  change torusPoint (K := R) (torusCoordinates (AlgHom.id H (torusRing H J))) _ = _
  rw [torusPoint_var]
  rcases p with ⟨j,b⟩
  cases b <;> rfl

theorem scalar_comm [Algebra R H] (r : R) :
    torusScalar R H J (algebraMap R (torusRing R J) r) =
      algebraMap H (torusRing H J) (algebraMap R H r) := by
  let _ : Algebra R (torusRing H J) :=
    ((algebraMap H (torusRing H J)).comp (algebraMap R H)).toAlgebra
  exact (torusPoint (K := R) (torusCoordinates (AlgHom.id H (torusRing H J)))).commutes r

def torusLift [Algebra R H] : schemeTorus H J ⟶
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R H)))).obj (schemeTorus R J) :=
  Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom (torusScalar R H J)))
    (schemeTorus H J).hom (by
      change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))) =
        Spec.map (CommRingCat.ofHom (algebraMap H (torusRing H J))) ≫ _
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (scalar_comm R H J)))))
    (pullback.lift_snd _ _ _)

theorem scalar_point [Algebra R H] [Algebra H L] [Algebra R L] [IsScalarTower R H L]
    (z : J → Additive Lˣ) :
    (torusPoint (K := H) (fun j => (z j).toMul)).toRingHom.comp (torusScalar R H J) =
    (torusPoint (K := R) (fun j => (z j).toMul)).toRingHom := by
  let φ := torusPoint (K := H) (fun j => (z j).toMul)
  let a : torusRing R J →ₐ[R] L :=
    { φ.toRingHom.comp (torusScalar R H J) with
      commutes' := fun r => by
        change φ (torusScalar R H J _) = _
        rw [scalar_comm, φ.commutes, ← IsScalarTower.algebraMap_apply R H L] }
  suffices a = torusPoint (K := R) (fun j => (z j).toMul) from congrArg AlgHom.toRingHom this
  apply (torusRepresentable (K := R) («ι» := J) (L := L)).symm.injective
  funext j
  apply Units.ext
  change φ (torusScalar R H J (torusVariable (j,true))) =
    torusPoint (K := R) (fun j => (z j).toMul) (torusVariable (j,true))
  unfold φ
  rw [scalar_var, torusPoint_var, torusPoint_var]

theorem map_unit [Algebra R L] (z : J → Additive Rˣ) :
    (algebraMap R L).comp (torusPoint (K := R) (fun j => (z j).toMul)).toRingHom =
    (torusPoint (K := R) (fun j => Units.map (algebraMap R L).toMonoidHom (z j).toMul)).toRingHom := by
  let a := (Algebra.ofId R L).comp (torusPoint (K := R) (fun j => (z j).toMul))
  suffices a = torusPoint (K := R) (fun j => Units.map (algebraMap R L).toMonoidHom (z j).toMul)
    from congrArg AlgHom.toRingHom this
  apply (torusRepresentable (K := R) («ι» := J) (L := L)).symm.injective
  funext j
  apply Units.ext
  change algebraMap R L (torusPoint (K := R) (fun j => (z j).toMul) (torusVariable (j,true))) =
    torusPoint (K := R) (fun j => Units.map (algebraMap R L).toMonoidHom (z j).toMul)
      (torusVariable (j,true))
  rw [torusPoint_var, torusPoint_var]
  rfl

theorem unitSections_change [Algebra R L] (z : J → Additive Rˣ) :
    Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ (unitSections R J z).left =
    (unitPoint R L J (fun j => Additive.ofMul
      (Units.map (algebraMap R L).toMonoidHom (z j).toMul))).left := by
  change _ ≫ Spec.map (CommRingCat.ofHom
    (torusPoint (K := R) (fun j => (z j).toMul)).toRingHom) = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (map_unit R L J z))

theorem unitPoint_lift [Algebra R H] [Algebra H L] [Algebra R L] [IsScalarTower R H L]
    (z : J → Additive Lˣ) :
    (unitPoint H L J z ≫ torusLift R H J).left ≫
      pullback.fst (schemeTorus R J).hom (Spec.map (CommRingCat.ofHom (algebraMap R H))) =
      (unitPoint R L J z).left := by
  have h : (torusLift R H J).left ≫
      pullback.fst (schemeTorus R J).hom (Spec.map (CommRingCat.ofHom (algebraMap R H))) =
      Spec.map (CommRingCat.ofHom (torusScalar R H J)) := pullback.lift_fst _ _ _
  rw [Over.comp_left, Category.assoc, h]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (scalar_point R H L J z))

end Q484.Height.IntegralTorus
