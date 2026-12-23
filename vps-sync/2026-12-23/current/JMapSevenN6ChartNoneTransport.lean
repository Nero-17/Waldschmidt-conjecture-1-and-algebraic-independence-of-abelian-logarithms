import JMapSevenN6ChartLocalLinearRatios

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000

variable {Y Z : Scheme.{0}}

/-- Transport sections along the specified equality of opens. -/
def n6NoneTransport {V W : Y.Opens} (first : V = W) :
    Γ(Y,V) ≃+* Γ(Y,W) := by
  subst W
  exact RingEquiv.refl _

private theorem n6NoneTransport_app (π : Y ⟶ Z) (V : Z.Opens)
    (W : Y.Opens) (first : π ⁻¹ᵁ V = W)
    (a : Γ(Z,V)) (b : Γ(Y,W))
    (localEq : (W.ι ≫ π).appLE V ⊤ (by
      rw [Scheme.Hom.comp_preimage, first]
      exact W.ι_preimage_self.ge) a =
      W.ι.appLE W ⊤ W.ι_preimage_self.ge b) :
    n6NoneTransport first (π.app V a) = b := by
  subst W
  let D := π ⁻¹ᵁ V
  change π.app V a = b
  apply (ConcreteCategory.bijective_of_isIso (D.ι.appLE D ⊤ D.ι_preimage_self.ge)).1
  rw [Scheme.Hom.comp_appLE] at localEq
  exact localEq

theorem n6ChartNoneTransport {K I : Type} [Field K] {g : ℕ}
    (π : Y ⟶ space (Option (Fin g)) K) (e : Y ⟶ space I K) (i : I)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (s : Fin g → MvPolynomial I K) (hs : ∀ j, s j ∈ grading I K 1)
    (coord : ∀ j : Fin g,
      let W := e ⁻¹ᵁ U K i
      (W.ι ≫ π).appLE (U K none) ⊤ (by
        rw [Scheme.Hom.comp_preimage, first]
        exact W.ι_preimage_self.ge)
        (sectionEquiv K none (ratio K none (some j))) =
      W.ι.appLE W ⊤ W.ι_preimage_self.ge
        (n6LocalRatio e (X i) (s j) (degree_X K i) (hs j))) :
    ∀ j : Fin g, n6NoneTransport first
      (π.app (U K none) (sectionEquiv K none (ratio K none (some j)))) =
        e.app (U K i) (chartEquiv K i (specialize K i (s j))) := by
  intro j
  exact (n6NoneTransport_app π (U K none) _ first
    (sectionEquiv K none (ratio K none (some j)))
    (n6LocalRatio e (X i) (s j) (degree_X K i) (hs j)) (coord j)).trans
      (n6LocalRatio_specialize e i (s j) (hs j))

#print axioms n6ChartNoneTransport
end
end Q484.Projection
