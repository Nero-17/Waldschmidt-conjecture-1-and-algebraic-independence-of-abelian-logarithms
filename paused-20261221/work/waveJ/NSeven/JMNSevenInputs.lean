import Mathlib

open CategoryTheory AlgebraicGeometry Opposite

namespace Q484.Main

universe u

/-- The affine pullback, expressed in the spectra of its section rings,
gives the scalar extension property used by scalarExtensionIso. -/
theorem jmAffineSections {R S A B : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (i : A →ₐ[R] B)
    (sq : IsPullback
      (Spec.map (CommRingCat.ofHom i.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap S B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (D : Type u) [CommRing D] [Algebra R D] [Algebra S D]
    [IsScalarTower R S D] (k : A →ₐ[R] D) :
    ∃! f : B →ₐ[S] D, ∀ a, f (i a) = k a := by
  let x := CommRingCat.ofHom k.toRingHom
  let y := CommRingCat.ofHom (algebraMap S D)
  have hc : CommRingCat.ofHom (algebraMap R A) ≫ x =
      CommRingCat.ofHom (algebraMap R S) ≫ y := by
    ext r
    change k (algebraMap R A r) = algebraMap S D (algebraMap R S r)
    rw [k.commutes, ← IsScalarTower.algebraMap_apply R S D]
  have comm : Spec.map x ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map y ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, hc]
  let lift := sq.lift (Spec.map x) (Spec.map y) comm
  let b := (Scheme.Spec.preimage lift).unop
  have hb : Spec.map b = lift := Scheme.Spec.map_preimage lift
  have hinj {U V : CommRingCat.{u}} {f g : U ⟶ V}
      (e : Spec.map f = Spec.map g) : f = g :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective e)
  have left : CommRingCat.ofHom i.toRingHom ≫ b = x := by
    apply hinj
    rw [Spec.map_comp, hb]
    exact sq.lift_fst _ _ _
  have right : CommRingCat.ofHom (algebraMap S B) ≫ b = y := by
    apply hinj
    rw [Spec.map_comp, hb]
    exact sq.lift_snd _ _ _
  let f : B →ₐ[S] D := { b.hom with
    commutes' := fun s => congrArg (fun t : CommRingCat.of S ⟶ CommRingCat.of D => t s) right }
  refine ⟨f, fun a => congrArg (fun t : CommRingCat.of A ⟶ CommRingCat.of D => t a) left, ?_⟩
  intro g hg
  have eg : CommRingCat.ofHom g.toRingHom = b := by
    apply hinj
    apply sq.hom_ext
    · rw [← Spec.map_comp, ← Spec.map_comp, left]
      congr 1
      ext a
      exact hg a
    · rw [← Spec.map_comp, ← Spec.map_comp, right]
      congr 1
      ext s
      exact g.commutes s
  ext z
  exact congrArg (fun t : CommRingCat.of B ⟶ CommRingCat.of D => t z) eg

#print axioms jmAffineSections

end Q484.Main
