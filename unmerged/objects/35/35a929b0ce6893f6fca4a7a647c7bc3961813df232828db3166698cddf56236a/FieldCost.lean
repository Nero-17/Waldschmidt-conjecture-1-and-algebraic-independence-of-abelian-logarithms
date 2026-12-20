import Q484.HeightFull.StrictUnramified
import Q484.HeightFull.LocalUnramified

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper IntermediateField

variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [LinearOrder I] [Fintype I]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

set_option maxHeartbeats 2400000 in
theorem composite_cost (N : ℕ) [NeZero N]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D F : IntermediateField K Ω) [FiniteDimensional K D] [FiniteDimensional K F] [Normal K F]
    (shape : IsColumnComposite G B N R D F)
    (degree : Module.finrank K F ≤ Module.finrank K (normalClosure K D Ω) * N ^ labelExponent I)
    (lower : Module.finrank K (normalClosure K D Ω) ≤ N)
    (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l)
    (ground : letI : NumberField (normalClosure K D Ω) := towerNumberField K _
              unramifiedOutside K (normalClosure K D Ω) S)
    (models : ∀ q, N • q = restrictPoints G (fieldPointArrow K Ω) R →
      LocalModels G B N q i p S) :
    letI : NumberField F := towerNumberField K F
    (Module.finrank ℚ F : ℝ) + rootDiscr F ≤
      divisionBoundConstant K S * (N : ℝ) ^ (labelExponent I + 2) := by
  obtain ⟨q,hq,fin,normal,h⟩ := shape
  letI : NumberField F := towerNumberField K F
  letI : IsGalois K F := towerGalois K F
  letI : NumberField (normalClosure K D Ω) := towerNumberField K _
  letI : IsGalois K (normalClosure K D Ω) := towerGalois K _
  letI : NumberField (columnMinimal K Ω G B N q) := towerNumberField K _
  letI : IsGalois K (columnMinimal K Ω G B N q) := towerGalois K _
  apply orbit_division_cost K F S N (labelExponent I + 1) (NeZero.pos _) _ hS
  · apply unramified_composite (normalClosure K D Ω) (columnMinimal K Ω G B N q) F h
    · exact fun l hl hbad => ground l hl (fun hh => hbad (Finset.mem_union_left _ hh))
    · exact local_unramified G B N q i p hi hex S (models q hq) _ rfl
  · rw [pow_succ']
    exact degree.trans (Nat.mul_le_mul_right _ lower)

end Q484.Height

