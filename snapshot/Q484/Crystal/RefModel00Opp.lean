import Mathlib.CategoryTheory.Sums.Basic
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory Opposite
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v w z
variable {C : Type u} [Category.{v} C] {X : Type w} [Category.{z} X]
    (F G : (C ⊕ Discrete Unit)ᵒᵖ ⥤ X)
    (left : ∀ c : C, F.obj (op (.inl c)) ≅ G.obj (op (.inl c)))
    (natural : ∀ {a b : C} (f : a ⟶ b),
      F.map ((CategoryTheory.Sum.inl_ C (Discrete Unit)).map f).op ≫ (left a).hom =
        (left b).hom ≫ G.map ((CategoryTheory.Sum.inl_ C (Discrete Unit)).map f).op)
    (point : F.obj (op (.inr ⟨()⟩)) ≅ G.obj (op (.inr ⟨()⟩)))

def refModel00OppComponent (t : C ⊕ Discrete Unit) :
    F.obj (op t) ≅ G.obj (op t) :=
  match t with
  | .inl c => left c
  | .inr ⟨()⟩ => point

def refModel00Opp : F ≅ G :=
  NatIso.ofComponents (fun t => refModel00OppComponent F G left point t.unop) (by
    intro a b f
    have h : ∀ {s t : C ⊕ Discrete Unit} (g : s ⟶ t),
        F.map g.op ≫ (refModel00OppComponent F G left point s).hom =
          (refModel00OppComponent F G left point t).hom ≫ G.map g.op := by
      intro s t g
      cases g with
      | inl x y k => exact natural k
      | inr x y k =>
        obtain ⟨⟨⟩⟩ := x
        obtain ⟨⟨⟩⟩ := y
        have hk : k = 𝟙 (Discrete.mk ()) := Subsingleton.elim _ _
        rw [hk, Functor.map_id, op_id, Functor.map_id, Functor.map_id,
          Category.id_comp, Category.comp_id]
    exact h f.unop)

theorem refModel00OppLeft (c : C) :
    (refModel00Opp F G left natural point).hom.app (op (.inl c)) = (left c).hom := rfl

theorem refModel00OppPoint :
    (refModel00Opp F G left natural point).hom.app (op (.inr ⟨()⟩)) = point.hom := rfl

#print axioms refModel00Opp
#print axioms refModel00OppLeft
#print axioms refModel00OppPoint
end
end Q484.Crystal.NeroFirstCopy
