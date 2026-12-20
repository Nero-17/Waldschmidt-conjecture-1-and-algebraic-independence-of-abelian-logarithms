import Q484.HeightFull.VectorOpenPoint
import Q484.Geometry.FieldTopology
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ] [Algebra F ℂ]
    [IsScalarTower K F ℂ] {C : AbelianVariety K}
local notation "H" => C.pointsOver F
local notation "E" => C.pointsOver ℂ

theorem markedFieldCoverFull {A : Type} [AddCommGroup A]
    (φ : H →+ A) (inj : Function.Injective φ) (mark : H) (q : A) (hm : φ mark = q)
    (baseMap : A →+ E) (emb : Function.Injective baseMap)
    (base : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a)
    (Q : E) (lift : Q = baseMap q) (U : C.variety.left.Opens)
    (cover : ∀ a : E, a ≠ 0 → a + Q ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U) :
    ∀ a, a ∉ ({0,-mark} : Set H) →
      a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range (vectorOpenMap C U).left := by
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ha
  have h₀ : baseMap (φ a) ≠ 0 := fun e =>
    ha.1 (inj (emb (by rw [map_zero,map_zero]; exact e)))
  have h₁ : baseMap (φ a) + Q ≠ 0 := by
    rw [ne_eq,lift,← hm,add_eq_zero_iff_eq_neg,← map_neg,← map_neg]
    exact fun e => ha.2 (inj (emb e))
  have h := cover _ h₀ h₁
  rw [base] at h
  change a.toMul.left ((fieldTowerArrow K F ℂ).left (⊥ : PrimeSpectrum ℂ)) ∈ U at h
  rw [Subsingleton.elim (α := PrimeSpectrum F) ((fieldTowerArrow K F ℂ).left (⊥ : PrimeSpectrum ℂ)) ⊥] at h
  exact ⟨⟨_,h⟩,rfl⟩
#print axioms markedFieldCoverFull
end Q484.HeightFull

