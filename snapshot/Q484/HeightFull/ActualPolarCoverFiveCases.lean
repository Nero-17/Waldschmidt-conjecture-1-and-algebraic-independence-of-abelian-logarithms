import Q484.HeightFull.ActualVectorAtlasGroupGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
local notation "σ" => A.variety.hom
def polarPairIn (D : (pullback σ σ).Opens) (P Q : A.pointsOver ℂ) : Prop :=
  ∃ t : Spec (.of ℂ) ⟶ D.toScheme, t ≫ D.ι = (lift P.toMul Q.toMul).left

theorem actualPolarCoverFiveCases {I J : Type}
    (B : I → (pullback σ σ).Opens) (C : J → (pullback σ σ).Opens)
    (uuu : ∀ P Q : A.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
      ∃ i, polarPairIn (A := A) (B i) P Q)
    (uvu : ∀ P : A.pointsOver ℂ, P ≠ 0 → ∃ i, polarPairIn (A := A) (B i) P 0)
    (vuu : ∀ Q : A.pointsOver ℂ, Q ≠ 0 → ∃ i, polarPairIn (A := A) (B i) 0 Q)
    (uuv : ∀ P Q : A.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q = 0 →
      ∃ j, polarPairIn (A := A) (C j) P Q)
    (vvv : ∃ j, polarPairIn (A := A) (C j) 0 0)
    (P Q : A.pointsOver ℂ) : ∃ k, polarPairIn (A := A) (Sum.elim B C k) P Q := by
  by_cases hp : P = 0
  · subst P
    by_cases hq : Q = 0
    · subst Q
      obtain ⟨j,h⟩ := vvv
      exact ⟨.inr j,h⟩
    obtain ⟨i,h⟩ := vuu Q hq
    exact ⟨.inl i,h⟩
  by_cases hq : Q = 0
  · subst Q
    obtain ⟨i,h⟩ := uvu P hp
    exact ⟨.inl i,h⟩
  by_cases hs : P + Q = 0
  · obtain ⟨j,h⟩ := uuv P Q hp hq hs
    exact ⟨.inr j,h⟩
  obtain ⟨i,h⟩ := uuu P Q hp hq hs
  exact ⟨.inl i,h⟩

#print axioms actualPolarCoverFiveCases
end
end Q484.HeightFull
