import N38Join
import Q484.Rank.ProjectedActual
import Q484.Rank.D11ActualCorollary24

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
attribute [local instance] AbelianVariety.ambientTopology
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2600000

theorem nestedClosureRankBound (refs : ClassicalReferences)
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
      IsOpen (V : Set (A.pointsOver ℚ_[p])) → ∀ U W : Submodule ℚ (lieSpace A.variety A.origin), U ≤ W →
      let projectedRank := fun U : Submodule ℚ (lieSpace A.variety A.origin) =>
        finrank ℚ_[p] ((Submodule.span ℚ_[p] (log ''
        (closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
          (V : Set (A.pointsOver ℚ_[p]))))).map (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ)
      projectedRank W ≤ projectedRank U ∧
      projectedRank U - projectedRank W ≤ finrank ℚ W - finrank ℚ U := by
  obtain ⟨n,D,hD,log,hc,hn,hq⟩ :=
    intrinsicClosurePositionActual refs flux seed A simple milne p
  refine ⟨n,D,hD,log,hc,hn,?_⟩
  intro Γ V hV U W hUW
  dsimp only
  rw [hq Γ V hV W, hq Γ V hV U]
  have hd := (LinearEquiv.ofBijective (parameterDifferential A D) hD.2)
  letI := Module.Finite.of_injective hd.toLinearMap hd.injective
  have hdim := Submodule.finrank_mono hUW
  omega

end Q484.Main
