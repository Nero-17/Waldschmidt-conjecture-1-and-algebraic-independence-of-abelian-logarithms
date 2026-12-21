import JSHeightOpens
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q484.Projection.ProjectiveChart
namespace Q484.Height.SegreChart
noncomputable section
variable {X Y S : Scheme.{0}} (p : X ⟶ S) (q : Y ⟶ S)
    (A : X.Opens) (B : Y.Opens)

def jaaPairOpen : (pullback p q).Opens :=
  (pullback.fst p q ⁻¹ᵁ A) ⊓ (pullback.snd p q ⁻¹ᵁ B)

def jaaPairMap : pullback (A.ι ≫ p) (B.ι ≫ q) ⟶ pullback p q :=
  pullback.lift (pullback.fst _ _ ≫ A.ι) (pullback.snd _ _ ≫ B.ι)
    (by rw [Category.assoc, Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem jaaPairMap_fst : jaaPairMap p q A B ≫ pullback.fst p q =
    pullback.fst (A.ι ≫ p) (B.ι ≫ q) ≫ A.ι := pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem jaaPairMap_snd : jaaPairMap p q A B ≫ pullback.snd p q =
    pullback.snd (A.ι ≫ p) (B.ι ≫ q) ≫ B.ι := pullback.lift_snd ..

theorem jaaPairMap_mem (x : ↥(pullback (A.ι ≫ p) (B.ι ≫ q) : Scheme.{0})) :
    jaaPairMap p q A B x ∈ jaaPairOpen p q A B := by
  constructor
  · change (jaaPairMap p q A B ≫ pullback.fst p q) x ∈ A
    rw [jaaPairMap_fst]
    exact (pullback.fst (A.ι ≫ p) (B.ι ≫ q) x).property
  · change (jaaPairMap p q A B ≫ pullback.snd p q) x ∈ B
    rw [jaaPairMap_snd]
    exact (pullback.snd (A.ι ≫ p) (B.ι ≫ q) x).property

def jaaPairIso : pullback (A.ι ≫ p) (B.ι ≫ q) ≅ (jaaPairOpen p q A B : Scheme) := by
  let D := jaaPairOpen p q A B
  let l := IsOpenImmersion.lift A.ι (D.ι ≫ pullback.fst p q) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, x.property.1⟩, rfl⟩)
  let r := IsOpenImmersion.lift B.ι (D.ι ≫ pullback.snd p q) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, x.property.2⟩, rfl⟩)
  have hl : l ≫ A.ι = D.ι ≫ pullback.fst p q := IsOpenImmersion.lift_fac .. 
  have hr : r ≫ B.ι = D.ι ≫ pullback.snd p q := IsOpenImmersion.lift_fac ..
  have hw : l ≫ A.ι ≫ p = r ≫ B.ι ≫ q := by
    rw [← Category.assoc, hl, ← Category.assoc r, hr, Category.assoc,
      Category.assoc, pullback.condition]
  let u := IsOpenImmersion.lift D.ι (jaaPairMap p q A B) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, jaaPairMap_mem p q A B x⟩, rfl⟩)
  have hu : u ≫ D.ι = jaaPairMap p q A B := IsOpenImmersion.lift_fac ..
  refine ⟨u, pullback.lift l r hw, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply (cancel_mono A.ι).1
      rw [Category.assoc u (pullback.lift l r hw), pullback.lift_fst, Category.assoc, hl,
        ← Category.assoc, hu, jaaPairMap_fst, Category.id_comp]
    · apply (cancel_mono B.ι).1
      rw [Category.assoc u (pullback.lift l r hw), pullback.lift_snd, Category.assoc, hr,
        ← Category.assoc, hu, jaaPairMap_snd, Category.id_comp]
  · apply (cancel_mono D.ι).1
    rw [Category.assoc, hu, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, jaaPairMap_fst, ← Category.assoc, pullback.lift_fst, hl]
    · rw [Category.assoc, jaaPairMap_snd, ← Category.assoc, pullback.lift_snd, hr]

theorem jaaPairIso_fac :
    (jaaPairIso p q A B).hom ≫ (jaaPairOpen p q A B).ι = jaaPairMap p q A B := by
  unfold jaaPairIso
  exact IsOpenImmersion.lift_fac ..

instance jaaPairMap_open : IsOpenImmersion (jaaPairMap p q A B) := by
  rw [← jaaPairIso_fac]
  infer_instance

theorem jaaPairMap_range : Set.range (jaaPairMap p q A B) =
    (jaaPairOpen p q A B : Set ↥(pullback p q : Scheme.{0})) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact jaaPairMap_mem p q A B y
  · intro hx
    refine ⟨(jaaPairIso p q A B).inv ⟨x,hx⟩, ?_⟩
    change ((jaaPairIso p q A B).inv ≫ jaaPairMap p q A B) ⟨x,hx⟩ = x
    rw [← jaaPairIso_fac, Iso.inv_hom_id_assoc]
    rfl

variable {I J : Type} (K : Type) [Field K]
    (f : space I K ⟶ S) (g : space J K ⟶ S) (i : I) (j : J)

abbrev jaaStandardPair := jaaPairMap f g (U K i) (U K j)

theorem jaaStandardPair_open : IsOpenImmersion (jaaStandardPair K f g i j) :=
  jaaPairMap_open f g (U K i) (U K j)

end
end Q484.Height.SegreChart
