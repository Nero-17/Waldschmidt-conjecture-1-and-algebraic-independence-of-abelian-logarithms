import Q484.HeightFull.PicGeoGlueOpen

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

structure PicGeoGlueAtlas (J : Type) where
  U : J → Scheme
  V : J → J → Scheme
  f : ∀ i j, V i j ⟶ U i
  f_open : ∀ i j, IsOpenImmersion (f i j)
  f_id : ∀ i, IsIso (f i i)
  t : ∀ i j, V i j ⟶ V j i
  t_id : ∀ i, t i i = 𝟙 _
  t_inv : ∀ i j, t i j ≫ t j i = 𝟙 _
  compose : ∀ {T : Scheme} (i j k : J) (a : T ⟶ V i j) (b : T ⟶ V i k),
    a ≫ f i j = b ≫ f i k →
      ∃ c : T ⟶ V j k, c ≫ f j k = a ≫ t i j ≫ f j i ∧
        c ≫ t j k ≫ f k j = b ≫ t i k ≫ f k i

namespace PicGeoGlueAtlas
attribute [local instance] f_open
variable {J : Type} (C : PicGeoGlueAtlas J)

abbrev triple (i j k : J) := pullback (C.f i j) (C.f i k)
abbrev left (i j k : J) := pullback.fst (C.f i j) (C.f i k)
abbrev right (i j k : J) := pullback.snd (C.f i j) (C.f i k)
abbrev second (i j : J) := C.t i j ≫ C.f j i

def across (i j k : J) : C.triple i j k ⟶ C.V j k :=
  (C.compose i j k (C.left i j k) (C.right i j k) pullback.condition).choose

theorem across_first (i j k : J) :
    C.across i j k ≫ C.f j k = C.left i j k ≫ C.second i j :=
  (C.compose i j k (C.left i j k) (C.right i j k) pullback.condition).choose_spec.1

theorem across_second (i j k : J) :
    C.across i j k ≫ C.second j k = C.right i j k ≫ C.second i k :=
  (C.compose i j k (C.left i j k) (C.right i j k) pullback.condition).choose_spec.2

theorem transition_second (i j : J) : C.t i j ≫ C.second j i = C.f i j := by
  unfold second
  rw [← Category.assoc, C.t_inv, Category.id_comp]

def rotate (i j k : J) : C.triple i j k ⟶ C.triple j k i :=
  pullback.lift (C.across i j k) (C.left i j k ≫ C.t i j)
    ((C.across_first i j k).trans (Category.assoc _ _ _).symm)

@[reassoc] theorem rotate_right (i j k : J) :
    C.rotate i j k ≫ C.right j k i = C.left i j k ≫ C.t i j :=
  pullback.lift_snd _ _ _

@[reassoc] theorem rotate_left (i j k : J) :
    C.rotate i j k ≫ C.left j k i = C.across i j k :=
  pullback.lift_fst _ _ _

theorem rotate_cocycle (i j k : J) :
    C.rotate i j k ≫ C.rotate j k i ≫ C.rotate k i j = 𝟙 _ := by
  rw [← cancel_mono (C.left i j k), ← cancel_mono (C.f i j),
    Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
    C.rotate_left_assoc, C.across_first, C.rotate_left_assoc, C.across_second,
    C.rotate_right_assoc, C.transition_second]

def glue : Scheme.GlueData.{0} where
  J := J
  U := C.U
  V := fun p => C.V p.1 p.2
  f := C.f
  f_id := C.f_id
  t := C.t
  t_id := C.t_id
  t' := C.rotate
  t_fac := C.rotate_right
  cocycle := C.rotate_cocycle
  f_open := C.f_open

#print axioms rotate_cocycle
end PicGeoGlueAtlas
end
end Q484.HeightFull
