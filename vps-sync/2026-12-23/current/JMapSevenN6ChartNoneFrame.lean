import JMapSevenN6ChartLocalLinearRatios
import JMapSevenN6ChartActualGlue
import JMapSevenN6ChartNoneTransport

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 6000000

private theorem n6_none_identity {K I : Type} [Field K] {g : ℕ}
    {Y : Scheme.{0}} (e : Y ⟶ space I K) (π : Y ⟶ space (Option (Fin g)) K)
    (i : I) (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (p : MvPolynomial I K) (hp : p ∈ grading I K 1) (eqp : p = X i)
    (a : Fin g) (s : MvPolynomial I K) (hs : s ∈ grading I K 1) :
    let V := e ⁻¹ᵁ Proj.basicOpen (grading I K) p
    let W := e ⁻¹ᵁ U K i
    (∃ h : (𝟙 V.toScheme ≫ V.ι ≫ π) ⁻¹ᵁ U K none = ⊤,
      coord (𝟙 V.toScheme ≫ V.ι ≫ π) none h (some a) =
        (𝟙 V.toScheme :).appTop (V.ι.appLE V ⊤ V.ι_preimage_self.ge
          (n6LocalRatio e p s hp hs))) →
    (W.ι ≫ π).appLE (U K none) ⊤ (by
      rw [Scheme.Hom.comp_preimage, first]
      exact W.ι_preimage_self.ge)
      (sectionEquiv K none (ratio K none (some a))) =
      W.ι.appLE W ⊤ W.ι_preimage_self.ge
        (n6LocalRatio e (X i) s (degree_X K i) hs) := by
  subst p
  intro V W test
  rw [Category.id_comp, Scheme.Hom.id_appTop] at test
  obtain ⟨h,eq⟩ := test
  exact eq

theorem n6_chart_none_frame {K I : Type} [Field K] {g : ℕ}
    (X₀ : Over (Spec (.of K))) (e : X₀.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = X₀.hom) (i : I)
    (v : Option (Fin g) → MvPolynomial I K) (hv : ∀ j, v j ∈ grading I K 1)
    (h0 : v none = X i)
    (cover : ∀ x : X₀.left, ∃ j, x ∈ e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)) :
    let D := fun j => e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)
    let r := fun j k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge
      (n6LocalRatio e (v j) (v k) (hv j) (hv k))
    ∃ f : ∀ j, (D j).toScheme ⟶ (U K j).toScheme,
      let m := fun j => f j ≫ (U K j).ι
      ∃ π : X₀.left ⟶ space (Option (Fin g)) K,
        π ≫ projection _ K = X₀.hom ∧
        (∀ j, (D j).ι ≫ π = m j) ∧
        (∀ j, π ⁻¹ᵁ U K j = D j) ∧
        (∀ j, IsAffineOpen (π ⁻¹ᵁ U K j)) ∧
        (∀ j k, (D j).toScheme.basicOpen (r j k) = (D j).ι ⁻¹ᵁ D k) ∧
        (∀ j k (T : Scheme.{0}) (t : T ⟶ (D j).toScheme) (u : T ⟶ (D k).toScheme),
          t ≫ (D j).ι = u ≫ (D k).ι →
          (∀ a, t.appTop (r j k) * u.appTop (r k a) = t.appTop (r j a)) ∧
            t ≫ m j = u ≫ m k) ∧
        ∃ first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i,
          (∀ j : Fin g,
            let W := e ⁻¹ᵁ U K i
            (W.ι ≫ π).appLE (U K none) ⊤ (by
              rw [Scheme.Hom.comp_preimage, first]
              exact W.ι_preimage_self.ge)
              (sectionEquiv K none (ratio K none (some j))) =
            W.ι.appLE W ⊤ W.ι_preimage_self.ge
              (n6LocalRatio e (X i) (v (some j)) (degree_X K i) (hv (some j)))) ∧
          ∀ j : Fin g, n6NoneTransport first
            (π.app (U K none) (sectionEquiv K none (ratio K none (some j)))) =
              e.app (U K i) (chartEquiv K i (specialize K i (v (some j)))) := by
  intro D r
  obtain ⟨f,π,base,localMap,pre,first,aff,locus,compat,frames⟩ :=
    n6_chart_actual_glue X₀ e he i v hv h0 cover
  refine ⟨f,π,base,localMap,pre,aff,locus,compat,first,?_⟩
  obtain ⟨h,eq⟩ := frames none (D none).toScheme (𝟙 _)
  have localCoord (j : Fin g) :=
    n6_none_identity e π i first (v none) (hv none) h0 j (v (some j)) (hv (some j))
      ⟨h,eq (some j)⟩
  exact ⟨localCoord, n6ChartNoneTransport π e i first (fun j => v (some j))
    (fun j => hv (some j)) localCoord⟩

#print axioms n6_chart_none_frame
end Q484.Projection
