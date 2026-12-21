import Q484.HeightFull.DescendActionUnique
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {R S T D W X : Scheme.{0}} {β : S ⟶ R} {z : T ⟶ R} {v : D ⟶ R}

theorem descendGraphPre {A : T.Opens}
    {d : pullback β (descendStageX z v A) ⟶ pullback β (descendStageX z v A)}
    {χ : X ⟶ S} {r : X ⟶ T} {x y : X ⟶ D}
    (a : W ⟶ X) (h : descendActionGraph β z v A d χ r x y) :
    descendActionGraph β z v A d (a ≫ χ) (a ≫ r) (a ≫ x) (a ≫ y) := by
  obtain ⟨g,hg,hr,hx,hy⟩ := h
  exact ⟨a ≫ g,by rw [Category.assoc,hg],by rw [Category.assoc,hr],
    by rw [Category.assoc,hx],by rw [Category.assoc,hy]⟩

theorem descendGraphCompose {A B C : T.Opens}
    {d : pullback β (descendStageX z v A) ⟶ pullback β (descendStageX z v A)}
    {e : pullback β (descendStageX z v B) ⟶ pullback β (descendStageX z v B)}
    {f : pullback β (descendStageX z v C) ⟶ pullback β (descendStageX z v C)}
    {χ : W ⟶ S} {r : W ⟶ T} {x y w w' : W ⟶ D}
    (h₁ : descendActionGraph β z v A d χ r x y)
    (h₂ : descendActionGraph β z v B e χ r y w)
    (h₃ : descendActionGraph β z v C f χ r x w')
    (hr : r ≫ z = χ ≫ β) (hx : x ≫ v = χ ≫ β)
    (hl : Set.range r ⊆ Set.range (A ⊓ B).ι)
    (triangle : let H := A ⊓ B
                let u := pullback.fst β (descendStageX z v H)
                let s := descendStageR β z v H
                let t := descendStageV β z v H
                ∃ a b, descendActionGraph β z v A d u s t a ∧
                  descendActionGraph β z v B e u s a b ∧
                  descendActionGraph β z v C f u s t b) : w = w' := by
  obtain ⟨g,hg,hs,ht⟩ := descendTriplePoint β z v (A ⊓ B) χ r hr
    (IsOpenImmersion.lift _ _ hl) (IsOpenImmersion.lift_fac _ _ hl) x hx
  change g ≫ descendStageR β z v (A ⊓ B) = r at hs
  change g ≫ descendStageV β z v (A ⊓ B) = x at ht
  obtain ⟨a,b,ha,hb,hc⟩ := triangle
  have k₁ := descendGraphPre g ha
  have k₂ := descendGraphPre g hb
  have k₃ := descendGraphPre g hc
  rw [hg,hs,ht] at k₁ k₃
  rw [hg,hs,descendActionUnique k₁ h₁] at k₂
  exact (descendActionUnique h₂ k₂).trans (descendActionUnique k₃ h₃)

#print axioms descendGraphCompose
end Q484.HeightFull
