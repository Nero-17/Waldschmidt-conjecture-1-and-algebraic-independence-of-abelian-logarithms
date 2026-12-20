import Q484.Rank.ClosurePositionActual
import Q484.Rank.ProjectedActual
import Q484.Rank.D11ActualCorollary24

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
attribute [local instance] AbelianVariety.ambientTopology
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2600000

/-- One normalized logarithm computes every rational quotient rank even
after restricting the closure to an arbitrary open subgroup. -/
theorem intrinsicClosurePositionActual (refs : ClassicalReferences)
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
      finrank ℚ_[p] ((Submodule.span ℚ_[p] (log ''
        (closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
          (V : Set (A.pointsOver ℚ_[p]))))).map (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ) =
          min (finrank ℤ Γ) (finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U) := by
  obtain ⟨n,D,hD,log,hc,hn,hq⟩ :=
    closurePositionActual refs flux seed A simple milne p
  refine ⟨n,D,hD,log,hc,hn,?_⟩
  intro Γ V hV U
  have hb : Function.Bijective (parameterDifferential A D) := hD.2
  have hd := (LinearEquiv.ofBijective (parameterDifferential A D) hb).finrank_eq
  rw [finrank_pi, Fintype.card_fin] at hd
  have hi : Function.Injective ((parameterDifferential A D).comp U.subtype) :=
    hb.1.comp Subtype.val_injective
  have hu := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp, Submodule.range_subtype] at hu
  rw [hq Γ V hV (U.map (parameterDifferential A D)), hu, hd]

end Q484.Main
