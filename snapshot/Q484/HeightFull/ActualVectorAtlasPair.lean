import Q484.HeightFull.PicTotalCharts

namespace Q484.HeightFull.ActualVectorAtlas
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X Y W : Scheme.{0}}

abbrev patch (X Y : Scheme.{0}) : Bool → Scheme.{0}
  | false => X
  | true => Y

abbrev meet (X Y W : Scheme.{0}) : Bool → Bool → Scheme.{0}
  | false, false => X
  | true, true => Y
  | _, _ => W

def leg (f : W ⟶ X) (g : W ⟶ Y) : ∀ i j, meet X Y W i j ⟶ patch X Y i
  | false, false => 𝟙 X
  | false, true => f
  | true, false => g
  | true, true => 𝟙 Y

def swap (X Y W : Scheme.{0}) : ∀ i j, meet X Y W i j ⟶ meet X Y W j i
  | false, false => 𝟙 X
  | false, true => 𝟙 W
  | true, false => 𝟙 W
  | true, true => 𝟙 Y

def pair (f : W ⟶ X) (g : W ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] :
    PicGeoGlueAtlas Bool where
  U := patch X Y
  V := meet X Y W
  f := leg f g
  f_open := by intro i j; cases i <;> cases j <;> simp only [leg,meet,patch] <;> infer_instance
  f_id := by intro i; cases i <;> simp only [leg,meet,patch] <;> infer_instance
  t := swap X Y W
  t_id := by intro i; cases i <;> rfl
  t_inv := by intro i j; cases i <;> cases j <;> simp [swap,meet]
  compose := by
    intro T i j k a b h
    cases i <;> cases j <;> cases k <;>
      simp only [leg,swap,meet,patch,Category.id_comp,Category.comp_id] at h ⊢
    · exact ⟨a,rfl,h⟩
    · exact ⟨b,h.symm,rfl⟩
    · exact ⟨a,rfl,h⟩
    · exact ⟨a ≫ g,rfl,congrArg (fun z => z ≫ g) ((cancel_mono f).mp h)⟩
    · exact ⟨a ≫ f,rfl,congrArg (fun z => z ≫ f) ((cancel_mono g).mp h)⟩
    · exact ⟨a,rfl,h⟩
    · exact ⟨b,h.symm,rfl⟩
    · exact ⟨a,rfl,h⟩

#print axioms pair
end
end Q484.HeightFull.ActualVectorAtlas
