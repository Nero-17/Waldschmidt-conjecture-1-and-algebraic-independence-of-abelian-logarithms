import Q484.HeightFull.ActionPointComplement
import Q484.HeightFull.ActionOriginLift
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] (C : AbelianVariety K)
local notation "E" => C.pointsOver ℂ
local notation "H" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

theorem actionThreeOpens (x : H) (q : E)
    (hq : restrictPoints C.variety (fieldPointArrow K ℂ) x = q) (hn : q ≠ 0)
    (P : C.variety.left.Opens) (hP : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P) :
    ∃ U V W : C.variety.left.Opens,
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U ↔ a ≠ 0 ∧ a+q ≠ 0) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ↔
        a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a+q ≠ 0) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W ↔
        (a+q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a ≠ 0) ∧
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ∧
      (-q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W ∧
      ∃ o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C V, o ≫ vectorOpenMap C V = 1 := by
  obtain ⟨A,hA⟩ := actionPointComplement C 0
  obtain ⟨B,hB⟩ := actionPointComplement C (-x)
  simp only [map_zero] at hA
  simp only [map_neg,hq,ne_eq,← add_eq_zero_iff_eq_neg] at hB
  have ht (a : E) : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (pointTranslation x).left ⁻¹ᵁ P ↔
      (a+q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P := by
    change (a.toMul ≫ pointTranslation x).left (⊥ : PrimeSpectrum ℂ) ∈ P ↔ _
    rw [actionTranslationComplex C x a,hq]
  have hv : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ⊓ B :=
    ⟨hP,(hB 0).mpr (by simpa using hn)⟩
  refine ⟨A ⊓ B,P ⊓ B,((pointTranslation x).left ⁻¹ᵁ P) ⊓ A,
    fun a => and_congr (hA a) (hB a),fun a => and_congr Iff.rfl (hB a),
    fun a => and_congr (ht a) (hA a), hv, ?_,(actionOriginLift C _).mp hv⟩
  exact ⟨(ht _).mpr (by rw [neg_add_cancel]; exact hP),(hA _).mpr (neg_ne_zero.mpr hn)⟩
#print axioms actionThreeOpens
end Q484.HeightFull
