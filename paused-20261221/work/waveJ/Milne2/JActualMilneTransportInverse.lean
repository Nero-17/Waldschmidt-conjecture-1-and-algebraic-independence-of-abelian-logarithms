import JActualMilnePowerGroupIso
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

theorem actualMilneTransportInverse {P Q W : AbelianVariety ℚ}
    (s : MilneDegreeSections25 P) (e : P.variety ≅ Q.variety)
    [IsMonHom e.inv] (a : W.variety ⟶ Q.variety) [IsMonHom a]
    (hf : IsFinite a.left) (hs : Surjective a.left) :
    Flat a.left ∧ ∃ (u : Q.variety ⟶ W.variety) (_hu : IsMonHom u),
      ∀ y : Q.variety.left,
        a ≫ u = W.multiplication ((a ≫ e.inv).left.finrank (e.inv.left y)) := by
  have hf' : IsFinite (a ≫ e.inv).left := by
    change IsFinite (a.left ≫ e.inv.left)
    infer_instance
  have hs' : Surjective (a ≫ e.inv).left := by
    change Surjective (a.left ≫ e.inv.left)
    infer_instance
  obtain ⟨ht,u,hu,hinv⟩ :=
    (d11MilneSectionsOfDegree25 P s).inverse W (a ≫ e.inv) hf' hs'
  have hflat : Flat a.left := by
    have hc : Flat ((a ≫ e.inv) ≫ e.hom).left := by
      change Flat ((a ≫ e.inv).left ≫ e.hom.left)
      infer_instance
    simpa only [Category.assoc, e.inv_hom_id, Category.comp_id] using hc
  refine ⟨hflat,e.inv ≫ u,inferInstance,?_⟩
  intro y
  rw [← Category.assoc]
  exact hinv (e.inv.left y)

end Q484.Main
