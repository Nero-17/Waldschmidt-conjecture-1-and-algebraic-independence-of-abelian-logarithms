import Q484.Refs25.Torsion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local
noncomputable section

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

abbrev fwBase : Scheme := pullback (incidencePower (Fin k) A.variety).hom s

def fwClosed (Z : Set (incidencePower (Fin k) A.variety).left) :
    Set (fwBase A s k) :=
  (pullback.fst (incidencePower (Fin k) A.variety).hom s) ⁻¹' Z

theorem fwClosed_isClosed (Z : Set (incidencePower (Fin k) A.variety).left)
    (hz : IsClosed Z) : IsClosed (fwClosed A s k Z) :=
  hz.preimage (pullback.fst (incidencePower (Fin k) A.variety).hom s).continuous

/-- The structural map is fixed throughout the count. -/
def fwPointEquiv :
    (Over.mk s ⟶ incidencePower (Fin k) A.variety) ≃
    (fieldSource L ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)) where
  toFun x := Over.homMk
    (pullback.lift x.left (𝟙 _) (by rw [Over.w, Category.id_comp]; rfl))
    (pullback.lift_snd _ _ _)
  invFun y := Over.homMk
    (y.left ≫ pullback.fst (incidencePower (Fin k) A.variety).hom s) (by
      have h : y.left ≫ pullback.snd (incidencePower (Fin k) A.variety).hom s =
          𝟙 _ := Over.w y
      rw [Category.assoc, pullback.condition, ← Category.assoc, h]
      exact Category.id_comp s)
  left_inv x := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  right_inv y := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w y).symm

def fwEval (u : Fin k → (Over.mk s ⟶ A.variety)) : (fwBase A s k : Scheme) :=
  (fwPointEquiv A s k (Pi.lift u)).left (⊥ : PrimeSpectrum L)

theorem fwEval_mem (Z : Set (incidencePower (Fin k) A.variety).left)
    (u : Fin k → (Over.mk s ⟶ A.variety)) :
    fwEval A s k u ∈ fwClosed A s k Z ↔ (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z := by
  have h : (fwPointEquiv A s k (Pi.lift u)).left ≫
      pullback.fst (incidencePower (Fin k) A.variety).hom s = (Pi.lift u).left :=
    pullback.lift_fst _ _ _
  change ((fwPointEquiv A s k (Pi.lift u)).left ≫
    pullback.fst (incidencePower (Fin k) A.variety).hom s) (⊥ : PrimeSpectrum L) ∈ Z ↔ _
  rw [h]

end
end Q484.Local
