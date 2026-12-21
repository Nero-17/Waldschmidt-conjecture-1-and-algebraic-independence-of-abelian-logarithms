import Q484.HeightFull.PicTotalGraph
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G B X Y : Scheme.{0}}

abbrev PicTri (G : Scheme.{0}) :=
  ∀ T : Scheme.{0}, (T ⟶ G) → (T ⟶ G) → (T ⟶ G) → Prop

def PicTriNat (R : PicTri G) : Prop :=
  ∀ {T U : Scheme.{0}} (f : U ⟶ T) (x y z : T ⟶ G),
    R T x y z → R U (f ≫ x) (f ≫ y) (f ≫ z)

def PicTriLocal (R : PicTri G) (x y z : X ⟶ G) : Prop :=
  ∀ t : X, ∃ V : X.Opens, t ∈ V ∧ R _ (V.ι ≫ x) (V.ι ≫ y) (V.ι ≫ z)

variable {R : PicTri G}

theorem picTriPre (nat : PicTriNat R) {x y z : X ⟶ G}
    (h : PicTriLocal R x y z) (f : Y ⟶ X) :
    PicTriLocal R (f ≫ x) (f ≫ y) (f ≫ z) := by
  intro t
  obtain ⟨V,hV,hg⟩ := h (f t)
  let W := f ⁻¹ᵁ V
  refine ⟨W,hV,?_⟩
  let p := f.resLE V W le_rfl
  have hp : p ≫ V.ι = W.ι ≫ f := Scheme.Hom.resLE_comp_ι f le_rfl
  have a := nat p _ _ _ hg
  simpa only [← Category.assoc,hp] using a

theorem picTriUnique (nat : PicTriNat R)
    (unique : ∀ {T : Scheme.{0}} {x y z w : T ⟶ G}, R T x y z → R T x y w → z = w)
    {x y z w : X ⟶ G} (h : PicTriLocal R x y z) (k : PicTriLocal R x y w) :
    z = w := by
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨U,hu,hz⟩ := h t
  obtain ⟨V,hv,hw⟩ := k t
  refine ⟨U ⊓ V,⟨hu,hv⟩,?_⟩
  have a := nat (X.homOfLE (show U ⊓ V ≤ U from inf_le_left)) _ _ _ hz
  have b := nat (X.homOfLE (show U ⊓ V ≤ V from inf_le_right)) _ _ _ hw
  simp only [← Category.assoc,Scheme.homOfLE_ι] at a b
  exact unique a b

theorem picTriSolve (π : G ⟶ B) (b : X ⟶ B) (x y : X ⟶ G)
    (nat : PicTriNat R)
    (unique : ∀ {T : Scheme.{0}} {u v z w : T ⟶ G}, R T u v z → R T u v w → z = w)
    (base : ∀ {T : Scheme.{0}} {f : T ⟶ X} {z : T ⟶ G},
      R T (f ≫ x) (f ≫ y) z → z ≫ π = f ≫ b)
    (ex : ∀ t : X, ∃ V : X.Opens, t ∈ V ∧ ∃ z : V.toScheme ⟶ G,
      R _ (V.ι ≫ x) (V.ι ≫ y) z) :
    ∃ m : X ⟶ G, m ≫ π = b ∧ PicTriLocal R x y m := by
  obtain ⟨m,hm,eval⟩ := picTotalGraph π b (fun T f z => R T (f ≫ x) (f ≫ y) z)
    (by
      intro T U g f z h
      simpa only [Category.assoc] using nat g _ _ _ h)
    (fun a c => unique a c) (fun h => base h) ex
  refine ⟨m,hm,?_⟩
  intro t
  obtain ⟨V,hV,z,hz⟩ := ex t
  refine ⟨V,hV,?_⟩
  rw [eval _ _ _ hz]
  exact hz

#print axioms picTriPre
#print axioms picTriUnique
#print axioms picTriSolve
end Q484.HeightFull
