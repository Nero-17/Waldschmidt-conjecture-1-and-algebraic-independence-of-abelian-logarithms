import N38Join
namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
attribute [local instance] AbelianVariety.ambientTopology
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2600000

theorem projectedClosureIndependentBasis (refs : ClassicalReferences)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    [Module.Finite ℤ A.points]
    (milne : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      d11MilneIsogeny24 P)
    (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
    ∃ log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p]),
      Continuous log ∧ A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
      ∀ (Γ : AddSubgroup A.points) (V : AddSubgroup (A.pointsOver ℚ_[p])),
      IsOpen (V : Set (A.pointsOver ℚ_[p])) → ∀ U : Submodule ℚ (lieSpace A.variety A.origin),
      let S := (Submodule.span ℚ_[p] (log ''
        (closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
          (V : Set (A.pointsOver ℚ_[p]))))).map
            (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ
      ∃ b : Module.Basis (Fin (min (finrank ℤ Γ)
          (finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U))) ℚ_[p] S,
        LinearIndependent ℚ_[p] (fun i => (b i).val) := by
  obtain ⟨n,D,hD,log,hc,hn,hq⟩ :=
    intrinsicClosurePositionActual refs flux seed A simple milne p
  refine ⟨n,D,hD,log,hc,hn,?_⟩
  intro Γ V hV U
  let S := (Submodule.span ℚ_[p] (log ''
    (closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))))).map
        (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ
  let b := (Module.finBasis ℚ_[p] S).reindex (finCongr (hq Γ V hV U))
  exact ⟨b, b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)⟩

end Q484.Main
