import Q484.HeightFull.PicTotalGraph
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem descendGlueIso {X Y S : Scheme.{0}} (p : X ⟶ S) (q : Y ⟶ S)
    (R : ∀ T : Scheme.{0}, (T ⟶ X) → (T ⟶ Y) → Prop)
    (nat : ∀ {T U : Scheme.{0}} (f : U ⟶ T) (x : T ⟶ X) (y : T ⟶ Y),
      R T x y → R U (f ≫ x) (f ≫ y))
    (right : ∀ {T : Scheme.{0}} {x : T ⟶ X} {y z : T ⟶ Y}, R T x y → R T x z → y = z)
    (left : ∀ {T : Scheme.{0}} {x z : T ⟶ X} {y : T ⟶ Y}, R T x y → R T z y → x = z)
    (base : ∀ {T : Scheme.{0}} {x : T ⟶ X} {y : T ⟶ Y}, R T x y → y ≫ q = x ≫ p)
    (src : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ y : U.toScheme ⟶ Y, R _ U.ι y)
    (tgt : ∀ y : Y, ∃ V : Y.Opens, y ∈ V ∧ ∃ x : V.toScheme ⟶ X, R _ x V.ι) :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧
      ∀ (T : Scheme.{0}) (x : T ⟶ X) (y : T ⟶ Y), R T x y → x ≫ e.hom = y := by
  obtain ⟨f,hf,ef⟩ := picTotalGraph q p R nat right base src
  obtain ⟨g,_,eg⟩ := picTotalGraph p q (fun T y x => R T x y)
    (fun k y x h => nat k x y h) (fun h k => left h k) (fun h => (base h).symm) tgt
  have hfg : f ≫ g = 𝟙 _ := by
    apply Scheme.hom_ext_of_forall
    intro x
    obtain ⟨U,hU,y,hy⟩ := src x
    exact ⟨U,hU,by rw [← Category.assoc,ef _ _ _ hy,eg _ _ _ hy,Category.comp_id]⟩
  have hgf : g ≫ f = 𝟙 _ := by
    apply Scheme.hom_ext_of_forall
    intro y
    obtain ⟨V,hV,x,hx⟩ := tgt y
    exact ⟨V,hV,by rw [← Category.assoc,eg _ _ _ hx,ef _ _ _ hx,Category.comp_id]⟩
  exact ⟨⟨f,g,hfg,hgf⟩,hf,ef⟩

#print axioms descendGlueIso
end Q484.HeightFull
