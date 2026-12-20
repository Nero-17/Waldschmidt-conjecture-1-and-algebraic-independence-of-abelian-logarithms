import JTorBase
import Mathlib.AlgebraicGeometry.ResidueField

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fw_field_cancel {L M : Type} [Field L] [Field M]
    (e : CommRingCat.of L ⟶ CommRingCat.of M) (X : Scheme.{0}) :
    Function.Injective (fun x : Spec (.of L) ⟶ X => Spec.map e ≫ x) := by
  intro x y
  obtain ⟨⟨p, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective x
  obtain ⟨⟨q, b⟩, rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective y
  intro h
  have eq : (⟨p, a ≫ e⟩ : Σ z : X, X.residueField z ⟶ CommRingCat.of M) =
      ⟨q, b ≫ e⟩ := by
    apply (Scheme.SpecToEquivOfField M X).symm.injective
    simpa only [Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp,
      Category.assoc] using h
  have hp : p = q := congrArg Sigma.fst eq
  subst q
  have hab : a ≫ e = b ≫ e := eq_of_heq (Sigma.mk.inj eq).2
  have : a = b := by
    ext r
    apply e.hom.injective
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hab) r
  subst b
  rfl

noncomputable def fw_torsion_extend_embedding {K L M : Type}
    [Field K] [Field L] [Field M] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K))
    (e : CommRingCat.of L ⟶ CommRingCat.of M) (k N : ℕ) :
    {u : Fin k → (Over.mk s ⟶ A.variety) // ∀ i, u i ^ N = 1} ↪
    {u : Fin k → (Over.mk (Spec.map e ≫ s) ⟶ A.variety) // ∀ i, u i ^ N = 1} := by
  let f : Over.mk (Spec.map e ≫ s) ⟶ Over.mk s := Over.homMk (Spec.map e) rfl
  let g : (Over.mk s ⟶ A.variety) →* (Over.mk (Spec.map e ≫ s) ⟶ A.variety) :=
    { toFun := fun x => f ≫ x
      map_one' := by simp
      map_mul' := fun x y => MonObj.comp_mul _ _ _ }
  refine ⟨fun u => ⟨fun i => g (u.val i), fun i => ?_⟩, ?_⟩
  · rw [← map_pow, u.property i, map_one]
  · intro u v h
    apply Subtype.ext
    funext i
    apply Over.OverMorphism.ext
    apply fw_field_cancel e A.variety.left
    exact congrArg (fun z => z.left) (congrFun (congrArg Subtype.val h) i)

end Q484.Local
