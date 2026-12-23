import Mathlib

namespace Q484.CrystalFull
open CategoryTheory
universe u v w t

variable {C : Type v} [Category.{w} C] {X : C}
    {A : Type t} [AddCommGroup A]
    (P : C ⥤ ModuleCat.{u} ℤ) (e : P.obj X ≃+ A)

/-- Transport the geometric point action to the chosen additive coordinates. -/
def u15PointAction (f : X ⟶ X) : AddMonoid.End A :=
  e.toAddMonoidHom.comp ((P.map f).hom.toAddMonoidHom.comp e.symm.toAddMonoidHom)

theorem u15PointAction_apply (f : X ⟶ X) (a : A) :
    u15PointAction P e f a = e ((P.map f).hom (e.symm a)) := rfl

theorem u15PointAction_comp (f g : X ⟶ X) :
    u15PointAction P e (f ≫ g) =
      (u15PointAction P e g).comp (u15PointAction P e f) := by
  apply AddMonoidHom.ext
  intro a
  change e ((P.map (f ≫ g)).hom (e.symm a)) =
    e ((P.map g).hom (e.symm (e ((P.map f).hom (e.symm a)))))
  rw [P.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, e.symm_apply_apply]

theorem u15PointAction_injective [P.Faithful] :
    Function.Injective (u15PointAction P e) := by
  intro f g h
  apply P.map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have eq := DFunLike.congr_fun h (e x)
  change e ((P.map f).hom (e.symm (e x))) = e ((P.map g).hom (e.symm (e x))) at eq
  rw [e.symm_apply_apply] at eq
  exact e.injective eq

/-- U15comm at the matrix call u15ResidueGraphMatrixWithoutLift, after
selecting the residue model and its q-power action σ. Instantiate P with
the faithful geometric point functor and e with the additive identification
of its fibre at X with D.toAffine.Point. Supply the actual arrows β and φ.
Use pts below in that call, with the two geometric identifications hb and
hσ for b and σ. Replace P, its faithfulness instance, e, β, φ, hb and hσ
by the restored geometric data and proofs, then recheck U15comm. The
three following inputs hβφ, hφβ and faithful are supplied by this lemma. -/
theorem u15FaithfulPointTransport [P.Faithful] (β φ : X ⟶ X) :
    let pts := u15PointAction P e
    (∀ f a, pts f a = e ((P.map f).hom (e.symm a))) ∧
    pts (β ≫ φ) = (pts φ).comp (pts β) ∧
    pts (φ ≫ β) = (pts β).comp (pts φ) ∧
    Function.Injective pts ∧
    (pts (β ≫ φ) = pts (φ ≫ β) → β ≫ φ = φ ≫ β) := by
  intro pts
  exact ⟨u15PointAction_apply P e, u15PointAction_comp P e β φ,
    u15PointAction_comp P e φ β, u15PointAction_injective P e,
    fun h => u15PointAction_injective P e h⟩

#print axioms u15FaithfulPointTransport
end Q484.CrystalFull
