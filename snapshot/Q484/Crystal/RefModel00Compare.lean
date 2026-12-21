import Mathlib.CategoryTheory.Sums.Basic
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v w z
variable {C : Type u} [Category.{v} C] {X : Type w} [Category.{z} X]
    (F G : C ⊕ Discrete Unit ⥤ X)
    (left : ∀ c : C, F.obj (.inl c) ≅ G.obj (.inl c))
    (natural : ∀ {a b : C} (f : a ⟶ b),
      F.map ((CategoryTheory.Sum.inl_ C (Discrete Unit)).map f) ≫ (left b).hom =
        (left a).hom ≫ G.map ((CategoryTheory.Sum.inl_ C (Discrete Unit)).map f))
    (point : F.obj (.inr ⟨()⟩) ≅ G.obj (.inr ⟨()⟩))

include natural in
def refModel00Compare : F ≅ G :=
  Functor.sumIsoExt (F := F) (G := G)
    (NatIso.ofComponents left (fun {_ _} f => natural f))
    (NatIso.ofComponents (fun | ⟨()⟩ => point) (by
      rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
      have hf : f = 𝟙 (Discrete.mk ()) := Subsingleton.elim _ _
      rw [hf, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]))

theorem refModel00CompareLeft (c : C) :
    (refModel00Compare F G left natural point).hom.app (.inl c) = (left c).hom := rfl

theorem refModel00ComparePoint :
    (refModel00Compare F G left natural point).hom.app (.inr ⟨()⟩) = point.hom := rfl

#print axioms refModel00Compare
#print axioms refModel00CompareLeft
#print axioms refModel00ComparePoint
end
end Q484.Crystal.NeroFirstCopy
