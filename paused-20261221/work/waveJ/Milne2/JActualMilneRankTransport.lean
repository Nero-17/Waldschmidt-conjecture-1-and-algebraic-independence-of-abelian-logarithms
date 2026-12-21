import JActualMilneRankSquare
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

theorem actualMilneRankTransport {P Q W : AbelianVariety ℚ}
    (e : P.variety ≅ Q.variety) (a : W.variety ⟶ Q.variety)
    [Flat a.left] [IsFinite a.left] (y : Q.variety.left) :
    (a ≫ e.inv).left.finrank (e.inv.left y) = a.left.finrank y := by
  haveI : Flat (a ≫ e.inv).left := by
    change Flat (a.left ≫ e.inv.left)
    infer_instance
  haveI : IsFinite (a ≫ e.inv).left := by
    change IsFinite (a.left ≫ e.inv.left)
    infer_instance
  have h := actualMilneRankSquare e a
  have hs : h.isoPullback.hom ≫ pullback.snd (a ≫ e.inv).left e.inv.left = a.left := by
    simp
  have hr := Scheme.Hom.finrank_comp_left_of_isIso h.isoPullback.hom
    (pullback.snd (a ≫ e.inv).left e.inv.left)
  rw [hs] at hr
  rw [hr, Scheme.Hom.finrank_pullback_snd]

end Q484.Main
