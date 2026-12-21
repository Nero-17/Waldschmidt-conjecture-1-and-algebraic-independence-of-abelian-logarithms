import Q484.HeightFull.ActualVectorAtlasCharts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {S X D T : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)
local notation "p₁" => (𝔸(Unit; U.toScheme) ↘ U.toScheme)
local notation "p₂" => (𝔸(Unit; V.toScheme) ↘ V.toScheme)

theorem changeChart (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (x : T ⟶ (I₀).toScheme) (p : T ⟶ U.toScheme) (q : T ⟶ V.toScheme)
    (hp : x ≫ (I₀).ι = p ≫ U.ι) (hq : x ≫ (I₀).ι = q ≫ V.ι) (z : Γ(T,⊤)) :
    homOfVector p (fun _ : Unit => z) ≫ i =
      homOfVector q (fun _ : Unit => z + x.appTop d) ≫ j := by
  let a := homOfVector x (fun _ : Unit => z)
  have hl : a ≫ picGeoGlueFirst U V = homOfVector p (fun _ : Unit => z) := by
    apply picGeoFirstExt
    · rw [picGeoFirstBase, ← Category.assoc, ← Category.assoc (homOfVector p _)]
      unfold a
      rw [homOfVector_over,homOfVector_over,hp]
    · rw [picGeoFirstCoord]
      unfold a
      rw [homOfVector_appTop_coord,homOfVector_appTop_coord]
  have hr : a ≫ second U V d = homOfVector q (fun _ : Unit => z + x.appTop d) := by
    apply picGeoFirstExt
    · rw [Category.assoc,← commutes,← Category.assoc,hl,← Category.assoc,
        ← Category.assoc (homOfVector q _),homOfVector_over,homOfVector_over,← hp,hq]
    · unfold second
      rw [← Category.assoc,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
        map_appTop_coord,move_coord]
      unfold a
      rw [homOfVector_over,homOfVector_appTop_coord,homOfVector_appTop_coord]
  rw [← hl,← hr,Category.assoc,Category.assoc,glue]

theorem readChart (π : X ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ X)
    (sq : IsPullback p₁ i U.ι π) (p : D ⟶ U.toScheme) (r : D ⟶ X)
    (h : p ≫ U.ι = r ≫ π) :
    ∃ z : Γ(D,⊤), ∀ {T : Scheme.{0}} (a : T ⟶ D),
      homOfVector (a ≫ p) (fun _ : Unit => a.appTop z) ≫ i = a ≫ r := by
  let g := sq.lift p r h
  have h₁ : g ≫ p₁ = p := sq.lift_fst _ _ _
  have h₂ : g ≫ i = r := sq.lift_snd _ _ _
  refine ⟨g.appTop (coord U.toScheme ()),?_⟩
  intro T a
  have ha : homOfVector (a ≫ p) (fun _ : Unit => a.appTop (g.appTop (coord U.toScheme ()))) =
      a ≫ g := by
    apply AffineSpace.hom_ext
    · rw [homOfVector_over,Category.assoc,h₁]
    · intro k
      cases k
      rw [homOfVector_appTop_coord,Scheme.Hom.comp_appTop]
      rfl
  rw [ha,Category.assoc,h₂]

#print axioms changeChart
#print axioms readChart
end
end Q484.HeightFull.ActualVectorAtlas
