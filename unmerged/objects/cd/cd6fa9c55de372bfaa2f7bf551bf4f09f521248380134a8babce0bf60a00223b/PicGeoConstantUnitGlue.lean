import Q484.HeightFull.PicTotalGraph
import Q484.HeightFull.PicGeoGlueNat
import Q484.SingleCrystal.WindowTorusPoints
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Mixed Q484.JointCrystal.WindowTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem picGeoConstantUnitGlue {K : Type} [Field K] (X : Scheme.{0}) (b : X ⟶ Spec (.of K))
    (R : ∀ T : Scheme.{0}, (T ⟶ X) → Γ(T, ⊤)ˣ → Prop)
    (nat : ∀ {T V : Scheme.{0}} (g : V ⟶ T) (f : T ⟶ X) (a : Γ(T, ⊤)ˣ),
      R T f a → R V (g ≫ f) (picGeoGlueUnit g a))
    (uniq : ∀ {T : Scheme.{0}} {f : T ⟶ X} {a c : Γ(T,⊤)ˣ}, R T f a → R T f c → a = c)
    (ex : ∀ t : X, ∃ U : X.Opens, t ∈ U ∧ ∃ a : Γ(U.toScheme,⊤)ˣ, R _ U.ι a) :
    ∃ u : Γ(X,⊤)ˣ, ∀ (T : Scheme.{0}) (f : T ⟶ X) (a : Γ(T,⊤)ˣ),
      R T f a → picGeoGlueUnit f u = a := by
  let G := schemeTorus K Unit
  let P := fun (T : Scheme.{0}) (f : T ⟶ X) (z : T ⟶ G.left) =>
    ∃ p : Over.mk (f ≫ b) ⟶ G, p.left = z ∧ R T f (pointEquiv K Unit _ p ())
  have pn : ∀ {T V : Scheme.{0}} (g : V ⟶ T) (f : T ⟶ X) (z : T ⟶ G.left),
      P T f z → P V (g ≫ f) (g ≫ z) := by
    rintro T V g f z ⟨p,rfl,h⟩
    let k : Over.mk ((g ≫ f) ≫ b) ⟶ Over.mk (f ≫ b) :=
      Over.homMk g (Category.assoc g f b).symm
    refine ⟨k ≫ p,rfl,?_⟩
    rw [natural]
    exact nat g f _ h
  have pu : ∀ {T : Scheme.{0}} {f : T ⟶ X} {z y : T ⟶ G.left}, P T f z → P T f y → z = y := by
    rintro T f z y ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
    have e : p = q := by
      apply (pointEquiv K Unit _).injective
      funext j
      cases j
      exact uniq hp hq
    rw [e]
  have pb : ∀ {T : Scheme.{0}} {f : T ⟶ X} {z : T ⟶ G.left}, P T f z → z ≫ G.hom = f ≫ b := by
    rintro T f z ⟨p,rfl,_⟩
    exact Over.w p
  have lift (T : Scheme.{0}) (f : T ⟶ X) (a : Γ(T,⊤)ˣ) (ha : R T f a) :
      ∃ p : Over.mk (f ≫ b) ⟶ G, P T f p.left ∧ pointEquiv K Unit _ p () = a := by
    obtain ⟨p,h⟩ := (pointEquiv K Unit (Over.mk (f ≫ b))).surjective (fun _ => a)
    exact ⟨p,⟨p,rfl,by rw [h]; exact ha⟩,congrFun h ()⟩
  obtain ⟨m,hm,fac⟩ := picTotalGraph G.hom b P pn pu pb (by
    intro t
    obtain ⟨U,hU,a,ha⟩ := ex t
    obtain ⟨p,hp,_⟩ := lift _ _ a ha
    exact ⟨U,hU,p.left,hp⟩)
  let q : Over.mk b ⟶ G := Over.homMk m hm
  refine ⟨pointEquiv K Unit _ q (),?_⟩
  intro T f a ha
  obtain ⟨p,hp,he⟩ := lift T f a ha
  let k : Over.mk (f ≫ b) ⟶ Over.mk b := Over.homMk f rfl
  have e : k ≫ q = p := Over.OverMorphism.ext (fac T f p.left hp)
  exact (natural K Unit _ k q ()).symm.trans (by rw [e,he])

#print axioms picGeoConstantUnitGlue
end Q484.HeightFull
