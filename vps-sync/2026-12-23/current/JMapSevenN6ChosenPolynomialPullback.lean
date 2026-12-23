import JMapSevenN6ChosenChartProjection
import JMapSevenN6ChartNoneFrame
import Q484.Projection.TotalAlgebra
open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart MvPolynomial
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 6500000

private theorem n6ChosenScalar {K I : Type} [Field K]
    (Y : Over (Spec (.of K))) (f : Y.left ⟶ space I K)
    (hf : f ≫ projection I K = Y.hom) (i : I) (hV : IsAffineOpen (f ⁻¹ᵁ U K i))
    (a : K) :
    f.app (U K i) (chartEquiv K i (C a)) =
      algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i) a := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (affine_U K i) hV le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  have he : CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp C) ≫ f.app (U K i) =
      CommRingCat.ofHom (algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← chart_projection, ← Category.assoc (affine_U K i).isoSpec.inv]
    change Spec.map (f.app (U K i)) ≫ (affine_U K i).fromSpec ≫ projection I K = _
    rw [← Category.assoc (Spec.map (f.app (U K i))), h, Category.assoc, hf]
    exact sectionAlgebra_fromSpec (A := Y) _ hV
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

private theorem n6ChosenTransportScalar {K : Type} [Field K]
    (Y : Over (Spec (.of K))) {V W : Y.left.Opens} (h : V = W) (a : K) :
    n6NoneTransport h (algebraMap K Γ(Y.left,V) a) = algebraMap K Γ(Y.left,W) a := by
  subst W
  rfl

open Veronese
private theorem n6ChosenIdentity {K I : Type} [Field K] {g : ℕ}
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

theorem n6_chosen_polynomial_pullback {K I : Type} [Field K] {g : ℕ}
    (Y : Over (Spec (.of K))) (e : Y.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = Y.hom) (i : I)
    (v : Option (Fin g) → MvPolynomial I K) (hv : ∀ j, v j ∈ grading I K 1)
    (h0 : v none = X i) (π : Y.left ⟶ space (Option (Fin g)) K)
    (hπ : π ≫ projection _ K = Y.hom)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (frames :
      let D := fun j => e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)
      let r := fun j k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge
        (n6LocalRatio e (v j) (v k) (hv j) (hv k))
      ∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme),
        ∃ h : (t ≫ (D j).ι ≫ π) ⁻¹ᵁ U K j = ⊤,
          ∀ k, coord (t ≫ (D j).ι ≫ π) j h k = t.appTop (r j k)) :
    let q := (π.app (U K none)).hom.comp (chartEquiv K none).toRingHom
    ∀ f : MvPolynomial {j : Option (Fin g) // j ≠ none} K,
      n6NoneTransport first (q f) =
        e.app (U K i) (chartEquiv K i
          (eval₂Hom C (fun j : {j : Option (Fin g) // j ≠ none} => specialize K i (v j.val)) f)) := by
  intro q
  have coords := n6ChartNoneTransport π e i first (fun a => v (some a))
    (fun a => hv (some a)) (by
      intro a
      apply n6ChosenIdentity e π i first (v none) (hv none) h0 a (v (some a)) (hv (some a))
      obtain ⟨h,hr⟩ := frames none _ (𝟙 _)
      exact ⟨h,hr (some a)⟩)
  let sub := eval₂Hom (C : K →+* MvPolynomial {j : I // j ≠ i} K)
    (fun j : {j : Option (Fin g) // j ≠ none} => specialize K i (v j.val))
  have maps : (n6NoneTransport first).toRingHom.comp q =
      (e.app (U K i)).hom.comp ((chartEquiv K i).toRingHom.comp sub) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have ha := (affine_U K i).preimage e
      have hb : IsAffineOpen (π ⁻¹ᵁ U K none) := first.symm ▸ ha
      simp only [RingHom.comp_apply, sub, MvPolynomial.eval₂Hom_C]
      exact (congrArg (n6NoneTransport first) (n6ChosenScalar Y π hπ none hb a)).trans
        ((n6ChosenTransportScalar Y first a).trans (n6ChosenScalar Y e he i ha a).symm)
    · rintro ⟨j,hj⟩
      cases j with
      | none => exact (hj rfl).elim
      | some a =>
        simp only [RingHom.comp_apply, sub, MvPolynomial.eval₂Hom_X']
        exact (congrArg (fun z => n6NoneTransport first (π.app (U K none) z))
          (chartEquiv_X K none ⟨some a,hj⟩)).trans (coords a)
  exact fun f => DFunLike.congr_fun maps f

#print axioms n6_chosen_polynomial_pullback
end Q484.Projection
