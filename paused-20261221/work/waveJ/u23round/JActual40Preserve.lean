import JActual40
namespace Q484.Main
open Q484.Rank Q484.Geometry Module
open scoped CategoryTheory.MonObj Classical
theorem actual40_preservation (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ)
    (hall : waldschmidtAllSubgroups p A) :
        ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
          ∃ log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p]),
            A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
            ∀ (Γ : AddSubgroup A.points) (U : Submodule ℚ (lieSpace A.variety A.origin)),
              (finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
                log (A.extend ℚ_[p] x.val)))).map
                  (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ) =
                finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
                log (A.extend ℚ_[p] x.val)))).map
                  (rationalSubspace ℚ_[p] ((⊥ : Submodule ℚ (lieSpace A.variety A.origin)).map (parameterDifferential A D))).mkQ) ↔
                min (finrank ℤ Γ) (finrank ℚ (lieSpace A.variety A.origin)) ≤
                  finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U) := by
  obtain ⟨n,D,hD,log,hn,h⟩ := actual40_intrinsic p A hall
  refine ⟨n,D,hD,log,hn,?_⟩
  intro Γ U
  rw [h Γ U, h Γ ⊥, finrank_bot, Nat.sub_zero]
  omega
end Q484.Main
