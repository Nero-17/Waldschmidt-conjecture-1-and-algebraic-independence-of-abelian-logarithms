import Q484.HeightFull.DescendActionGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem descendActionUnique {R S T D X : Scheme.{0}} {β : S ⟶ R} {z : T ⟶ R}
    {v : D ⟶ R} {A : T.Opens}
    {d : pullback β (descendStageX z v A) ⟶ pullback β (descendStageX z v A)}
    {χ : X ⟶ S} {r : X ⟶ T} {q y y' : X ⟶ D}
    (h : descendActionGraph β z v A d χ r q y)
    (h' : descendActionGraph β z v A d χ r q y') : y = y' := by
  obtain ⟨g,hg,hr,hq,hy⟩ := h
  obtain ⟨g',hg',hr',hq',hy'⟩ := h'
  have he : g = g' := by
    apply pullback.hom_ext (hg.trans hg'.symm)
    apply pullback.hom_ext
    · apply (cancel_mono A.ι).mp
      simp only [Category.assoc]
      exact hr.trans hr'.symm
    · rw [Category.assoc,Category.assoc]
      exact hq.trans hq'.symm
  rw [← hy,← hy',he]

#print axioms descendActionUnique
end Q484.HeightFull
