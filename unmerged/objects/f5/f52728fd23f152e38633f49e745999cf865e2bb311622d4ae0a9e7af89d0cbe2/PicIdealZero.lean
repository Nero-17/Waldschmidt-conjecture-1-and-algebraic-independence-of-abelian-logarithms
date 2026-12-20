import Q484.Geometry.Translations
import Q484.Geometry.Abelian
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section
variable {K : Type} [Field K] (C : AbelianVariety K)
local notation "A" => C.variety
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
def picIdealSlice (x : BK) : A ⟶ A ⨯ A :=
  prod.lift ((Over.homMk C.variety.hom (Category.comp_id _) : A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ x.toMul) (𝟙 A)

theorem picIdealSlice_snd (x : BK) : picIdealSlice C x ≫ prod.snd = 𝟙 A := by
  unfold picIdealSlice
  rw [prod.lift_snd]

def picIdealSum : A ⨯ A ⟶ A :=
  ((Additive.ofMul (prod.fst : A ⨯ A ⟶ A) : schemePoints A (A ⨯ A)) +
    Additive.ofMul prod.snd).toMul

theorem picIdealSlice_sum (x : BK) :
    picIdealSlice C x ≫ picIdealSum C = pointTranslation x := by
  change (restrictPoints A (picIdealSlice C x)
    (Additive.ofMul prod.fst + Additive.ofMul prod.snd)).toMul = _
  rw [map_add]
  have h₁ : restrictPoints A (picIdealSlice C x) (Additive.ofMul prod.fst) =
      restrictPoints A ((Over.homMk C.variety.hom (Category.comp_id _) : A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))))) x := by
    apply Additive.toMul.injective
    change picIdealSlice C x ≫ prod.fst = _
    unfold picIdealSlice
    rw [prod.lift_fst]
    rfl
  have h₂ : restrictPoints A (picIdealSlice C x) (Additive.ofMul prod.snd) =
      Additive.ofMul (𝟙 A) := by
    apply Additive.toMul.injective
    exact picIdealSlice_snd C x
  rw [h₁,h₂]
  rfl

universe u v

/-- Differences of restrictions of a common class on the product, with
geometrically connected parameter variety C. -/
def picIdealZeroByFamily {P : Type u} [AddCommGroup P] {D : Type v}
    (fiber : (A ⟶ A ⨯ A) → D → P) (L : P) : Prop :=
  ConnectedSpace ↥(pullback C.variety.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme) ∧
  ∃ (M : D) (u v : BK), L = fiber (picIdealSlice C u) M - fiber (picIdealSlice C v) M

theorem picIdealZero {P : Type u} [AddCommGroup P] {D : Type v}
    (pull : (A ⟶ A) → P → P) (family : (A ⨯ A ⟶ A) → P → D)
    (fiber : (A ⟶ A ⨯ A) → D → P)
    (identity : ∀ I : P, pull (𝟙 A) I = I)
    (comp : ∀ (f : A ⟶ A ⨯ A) (g : A ⨯ A ⟶ A) (I : P),
      fiber f (family g I) = pull (f ≫ g) I)
    (I : P) (x : BK) :
    picIdealZeroByFamily C fiber (pull (pointTranslation x) I - I) := by
  refine ⟨C.connected, family (picIdealSum C) I, x, 0, ?_⟩
  have hz : pointTranslation (0 : BK) = 𝟙 A := by
    unfold pointTranslation
    rw [map_zero, zero_add]
    rfl
  rw [comp, comp, picIdealSlice_sum, picIdealSlice_sum, hz, identity]
#print axioms picIdealZero
end
end Q484.HeightFull
