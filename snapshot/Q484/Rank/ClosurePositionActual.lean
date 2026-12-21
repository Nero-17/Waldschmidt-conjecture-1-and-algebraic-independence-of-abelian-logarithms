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
theorem closurePositionActual (refs : ClassicalReferences)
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
      IsOpen (V : Set (A.pointsOver ℚ_[p])) → ∀ U : Submodule ℚ (Fin n → ℚ),
      finrank ℚ_[p] ((Submodule.span ℚ_[p] (log ''
        (closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
          (V : Set (A.pointsOver ℚ_[p]))))).map (rationalSubspace ℚ_[p] U).mkQ) =
          min (finrank ℤ Γ) (n - finrank ℚ U) := by
  obtain ⟨n,D,hD,_,_,log,_,hc,_,_,_,hn,_,hq,_⟩ :=
    d11ActualCorollary24 refs flux seed A simple milne p
  refine ⟨n,D,hD,log,hc,hn,?_⟩
  intro Γ V hV U
  letI := ambientAbelian ℚ_[p] A
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  have him : Set.range (fun x : Γ => log (A.extend ℚ_[p] x.val)) =
      log '' (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_, ⟨x.val,x.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [log_span_closure_inter_open ℚ_[p] log hc _ V hV, ← him]
  exact hq Γ U

#print axioms closurePositionActual
end Q484.Main
