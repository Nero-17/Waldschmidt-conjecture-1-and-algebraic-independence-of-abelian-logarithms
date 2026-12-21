import Q484.HeightFull.PicTotalLocal
import Q484.HeightFull.PicTotalGroup
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S : Scheme.{0}} {G B : Over S} (π : G ⟶ B) {R : PicTri G.left}

def PicTriSolvable (R : PicTri G.left) (X : Over S) (x y : X ⟶ G) (b : X ⟶ B) : Prop :=
  (∀ {T : Scheme.{0}} {f : T ⟶ X.left} {z : T ⟶ G.left},
    R T (f ≫ x.left) (f ≫ y.left) z → z ≫ π.left = f ≫ b.left) ∧
  (∀ t : X.left, ∃ V : X.left.Opens, t ∈ V ∧ ∃ z : V.toScheme ⟶ G.left,
    R _ (V.ι ≫ x.left) (V.ι ≫ y.left) z)

theorem picTriOver (nat : PicTriNat R)
    (unique : ∀ {T : Scheme.{0}} {u v z w : T ⟶ G.left}, R T u v z → R T u v w → z = w)
    {X : Over S} {x y : X ⟶ G} {b : X ⟶ B} (sol : PicTriSolvable π R X x y b) :
    ∃ z : X ⟶ G, z ≫ π = b ∧ PicTriLocal R x.left y.left z.left := by
  obtain ⟨m,hm,h⟩ := picTriSolve π.left b.left x.left y.left nat unique sol.1 sol.2
  have hs : m ≫ G.hom = X.hom := by
    rw [← Over.w π,← Category.assoc,hm,Over.w]
  exact ⟨Over.homMk m hs,Over.OverMorphism.ext hm,h⟩

def picTriRev {T : Scheme.{0}} (r : PicTri T) : PicTri T :=
  fun U x z y => r U x y z

theorem picTotalTranslations [GrpObj B] (nat : PicTriNat R)
    (unique : ∀ {T : Scheme.{0}} {u v z w : T ⟶ G.left}, R T u v z → R T u v w → z = w)
    (cancel : ∀ {T : Scheme.{0}} {u v z w : T ⟶ G.left}, R T u z v → R T u w v → z = w)
    (prod : ∀ (X : Over S) (x y : X ⟶ G),
      PicTriSolvable π R X x y ((x ≫ π) * (y ≫ π)))
    (divide : ∀ (X : Over S) (x y : X ⟶ G),
      PicTriSolvable π (picTriRev R) X x y ((x ≫ π)⁻¹ * (y ≫ π))) :
    ∃ p : ∀ X : Over S, (X ⟶ G) → (X ⟶ G) → (X ⟶ G),
      (∀ {X Y : Over S} (f : Y ⟶ X) (x y : X ⟶ G), f ≫ p X x y = p Y (f ≫ x) (f ≫ y)) ∧
      (∀ X (x y : X ⟶ G), p X x y ≫ π = (x ≫ π) * (y ≫ π)) ∧
      (∀ X (x : X ⟶ G), Function.Bijective (p X x)) ∧
      ∀ X (x y : X ⟶ G), PicTriLocal R x.left y.left (p X x y).left := by
  choose p hp h using fun X x y => picTriOver π nat unique (prod X x y)
  have nr : PicTriNat (picTriRev R) := fun f x z y r => nat f x y z r
  refine ⟨p,?_,hp,?_,h⟩
  · intro X Y f x y
    exact Over.OverMorphism.ext (picTriUnique nat unique
      (picTriPre nat (h X x y) f.left) (h Y (f ≫ x) (f ≫ y)))
  intro X x
  constructor
  · intro y z eq
    have a := h X x y
    rw [eq] at a
    exact Over.OverMorphism.ext (picTriUnique nr cancel (x := x.left) (y := (p X x z).left) (z := y.left) (w := z.left) a (h X x z))
  · intro y
    obtain ⟨z,_,hz⟩ := picTriOver π nr cancel (divide X x y)
    exact ⟨z,Over.OverMorphism.ext (picTriUnique nat unique (h X x z) hz)⟩

#print axioms picTriOver
#print axioms picTotalTranslations
end Q484.HeightFull
