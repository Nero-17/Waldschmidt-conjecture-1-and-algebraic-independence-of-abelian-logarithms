import JMapSevenN6SectionFiniteProjection
import JMapSevenN6ChartNoneTransport

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem n6ProjectionRead {Y Z : Scheme.{0}} (π : Y ⟶ Z)
    (A : Z.Opens) (W : Y.Opens) (hd : π ⁻¹ᵁ A = W)
    (a : Γ(Z,A)) (b : Γ(Y,W))
    (ht : (W.ι ≫ π).appLE A ⊤ (by
      rw [Scheme.Hom.comp_preimage, hd]
      exact W.ι_preimage_self.ge) a = W.ι.appLE W ⊤ W.ι_preimage_self.ge b) :
    n6NoneTransport hd (π.app A a) = b ∧
    ∀ (V : Y.Opens) (hV : V ≤ W),
      π.appLE A V (hV.trans hd.ge) a = Y.presheaf.map (homOfLE hV).op b := by
  subst W
  let W := π ⁻¹ᵁ A
  have hab : π.app A a = b := by
    apply (ConcreteCategory.bijective_of_isIso (W.ι.appLE W ⊤ W.ι_preimage_self.ge)).1
    rw [Scheme.Hom.comp_appLE] at ht
    exact ht
  refine ⟨hab, ?_⟩
  intro V hV
  exact congrArg (fun c : Γ(Y,W) => Y.presheaf.map (homOfLE hV).op c) hab

theorem n6ProjectionRatioTransport {K I : Type} [Field K] {g : ℕ} {Y : Scheme.{0}}
    (e : Y ⟶ space I K) (v : Option (Fin g) → MvPolynomial I K)
    (hv : ∀ j, v j ∈ grading I K 1) (π : Y ⟶ space (Option (Fin g)) K) :
    let D := fun j => e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)
    let r := fun j k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge
      (n6LocalRatio e (v j) (v k) (hv j) (hv k))
    ∀ hd : ∀ j, π ⁻¹ᵁ U K j = D j,
    (∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme),
      ∃ h : (t ≫ (D j).ι ≫ π) ⁻¹ᵁ U K j = ⊤,
        ∀ k, coord (t ≫ (D j).ι ≫ π) j h k = t.appTop (r j k)) →
    ∀ j k, n6NoneTransport (hd j) (π.app (U K j) (sectionEquiv K j (ratio K j k))) =
      n6LocalRatio e (v j) (v k) (hv j) (hv k) ∧
    ∀ (V : Y.Opens) (hV : V ≤ D j),
      π.appLE (U K j) V (hV.trans (hd j).ge) (sectionEquiv K j (ratio K j k)) =
        Y.presheaf.map (homOfLE hV).op (n6LocalRatio e (v j) (v k) (hv j) (hv k)) := by
  intro D r hd frames j k
  have test := frames j (D j).toScheme (𝟙 _)
  rw [Category.id_comp] at test
  obtain ⟨h,values⟩ := test
  have value := values k
  rw [Scheme.Hom.id_appTop] at value
  exact n6ProjectionRead π (U K j) (D j) (hd j)
    (sectionEquiv K j (ratio K j k)) (n6LocalRatio e (v j) (v k) (hv j) (hv k)) value

#print axioms n6ProjectionRatioTransport
end Q484.Projection
