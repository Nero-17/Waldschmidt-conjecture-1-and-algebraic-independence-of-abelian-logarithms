import Q484.HeightFull.ActualVectorAtlasPair
import Q484.HeightFull.ActualVectorAtlasMove
import Q484.HeightFull.ActualVectorAtlas

namespace Q484.HeightFull.ActualVectorAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option quotPrecheck false

section
variable {X Y W S : Scheme.{0}} (f : W ⟶ X) (g : W ⟶ Y)
  [IsOpenImmersion f] [IsOpenImmersion g]

def legs (p : X ⟶ S) (q : Y ⟶ S) : ∀ i, patch X Y i ⟶ S
  | false => p
  | true => q

def descend (p : X ⟶ S) (q : Y ⟶ S) (h : f ≫ p = g ≫ q) :
    (pair f g).glue.glued ⟶ S := by
  fapply Multicoequalizer.desc
  · exact legs p q
  rintro ⟨i,j⟩
  change leg f g i j ≫ legs p q i = (swap X Y W i j ≫ leg f g j i) ≫ legs p q j
  cases i <;> cases j <;> simp only [leg,legs,swap,Category.id_comp] <;>
    first | exact h | exact h.symm

theorem descend_leg (p : X ⟶ S) (q : Y ⟶ S) (h : f ≫ p = g ≫ q) (i : Bool) :
    (pair f g).glue.ι i ≫ descend f g p q h = legs p q i :=
  Multicoequalizer.π_desc _ _ _ _ _
end

variable {S : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)
local notation "L₀" => 𝔸(Unit; (I₀).toScheme)
local notation "p₀" => (L₀ ↘ (I₀).toScheme)
local notation "p₁" => (𝔸(Unit; U.toScheme) ↘ U.toScheme)
local notation "p₂" => (𝔸(Unit; V.toScheme) ↘ V.toScheme)

def second (d : Γ((I₀).toScheme,⊤)) : L₀ ⟶ 𝔸(Unit; V.toScheme) :=
  (move d).hom ≫ AffineSpace.map Unit (S.homOfLE (show I₀ ≤ V from inf_le_right))

theorem second_open (d : Γ((I₀).toScheme,⊤)) : IsOpenImmersion (second U V d) := by
  haveI := picGeoGlueMapOpen (S.homOfLE (show I₀ ≤ V from inf_le_right))
  unfold second
  infer_instance

theorem commutes (d : Γ((I₀).toScheme,⊤)) :
    picGeoGlueFirst U V ≫ p₁ ≫ U.ι = second U V d ≫ p₂ ≫ V.ι := by
  have hm : (move d).hom ≫ p₀ = p₀ := (moveIso d).choose_spec.1
  unfold picGeoGlueFirst second
  rw [← Category.assoc, (isPullback_map (n := Unit) _).w, Category.assoc,
    Scheme.homOfLE_ι, Category.assoc (move d).hom,
    ← Category.assoc (AffineSpace.map _ _), (isPullback_map (n := Unit) _).w,
    Category.assoc _ (S.homOfLE _), Scheme.homOfLE_ι, ← Category.assoc, hm]

theorem total (d : Γ((I₀).toScheme,⊤)) :
    ∃ (T : Scheme.{0}) (π : T ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ T)
      (j : 𝔸(Unit; V.toScheme) ⟶ T),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ i ≫ π = p₁ ≫ U.ι ∧ j ≫ π = p₂ ≫ V.ι ∧
      picGeoGlueFirst U V ≫ i = second U V d ≫ j ∧
      (∀ x : T, x ∈ Set.range i ∨ x ∈ Set.range j) := by
  let f := picGeoGlueFirst U V
  let g := second U V d
  haveI : IsOpenImmersion f := picGeoGlueFirst_open U V
  haveI : IsOpenImmersion g := second_open U V d
  let D := (pair f g).glue
  have h := commutes U V d
  refine ⟨D.glued,descend f g _ _ h,D.ι false,D.ι true,?_,?_,
    descend_leg f g _ _ h false,descend_leg f g _ _ h true,?_,?_⟩
  · exact inferInstanceAs (IsOpenImmersion (D.ι false))
  · exact inferInstanceAs (IsOpenImmersion (D.ι true))
  · have e := D.glue_condition false true
    change 𝟙 _ ≫ g ≫ D.ι true = f ≫ D.ι false at e
    rw [Category.id_comp] at e
    exact e.symm
  · intro x
    obtain ⟨i,y,rfl⟩ := D.openCover.exists_eq x
    change Bool at i
    cases i
    · exact Or.inl ⟨y,rfl⟩
    · exact Or.inr ⟨y,rfl⟩

#print axioms total
end
end Q484.HeightFull.ActualVectorAtlas
