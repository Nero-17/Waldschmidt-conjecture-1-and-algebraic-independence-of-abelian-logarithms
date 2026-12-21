import Q484.Rank.ProjectedActual
namespace Q484.Main
open Q484.Rank Q484.Geometry Module
open scoped CategoryTheory.MonObj Classical
theorem actual40_intrinsic (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ)
    (h : waldschmidtAllSubgroups p A) :
        ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
          ∃ log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p]),
            A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
            ∀ (Γ : AddSubgroup A.points) (U : Submodule ℚ (lieSpace A.variety A.origin)),
              finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
                log (A.extend ℚ_[p] x.val)))).map
                  (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ) =
                min (finrank ℤ Γ) (finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U) := by
  exact waldschmidtAllSubgroups.intrinsic_projection p A h
end Q484.Main
