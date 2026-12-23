import JMapSevenN6ChartActualDrop
import JMapSevenN6ChartHyperplaneDrop
import JMapSevenN6ChartActualGlue
import JMapSevenN6ChartDominance
import Q484.Projection.VeroneseProper

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.N6SectionChoice
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 6000000

private theorem n6ChooseCuts {S : Type*} [TopologicalSpace S] {F : Type*}
    (pad : F) (zero : F → Set S)
    (closed : ∀ Z : Set S, IsClosed Z → ∀ f, IsClosed (Z ∩ zero f))
    (drop : ∀ Z : Set S, IsClosed Z → Z.Nonempty →
      ∃ f, cutHeight (Z ∩ zero f) < cutHeight Z)
    (n : ℕ) (Z : Set S) (hz : IsClosed Z) (bound : cutHeight Z ≤ n) :
    ∃ a : Fin n → F, ∀ x ∈ Z, ∃ j, x ∉ zero (a j) := by
  induction n generalizing Z with
  | zero =>
    exact ⟨fun _ => pad,fun x hx => ((cutHeight_positive Z ⟨x,hx⟩).not_ge bound).elim⟩
  | succ n ih =>
    by_cases hn : Z.Nonempty
    · obtain ⟨f,hf⟩ := drop Z hz hn
      obtain ⟨a,ha⟩ := ih (Z ∩ zero f) (closed Z hz f) (Nat.le_of_lt_succ (hf.trans_le bound))
      refine ⟨Fin.cons f a,?_⟩
      intro x hx
      by_cases h : x ∈ zero f
      · obtain ⟨j,hj⟩ := ha x ⟨hx,h⟩
        exact ⟨j.succ,by simpa only [Fin.cons_succ] using hj⟩
      · exact ⟨0,by simpa only [Fin.cons_zero] using h⟩
    · exact ⟨fun _ => pad,fun x hx => (hn ⟨x,hx⟩).elim⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem n6ChosenFinite {K : Type} [Field K] {g : ℕ}
    (X₀ : Over (Spec (.of K))) (π : X₀.left ⟶ space (Option (Fin g)) K)
    (base : π ≫ projection _ K = X₀.hom)
    (aff : ∀ j, IsAffineOpen (π ⁻¹ᵁ U K j)) (proper : IsProper X₀.hom) :
    IsFinite π := by
  have : IsProper (π ≫ projection _ K) := base.symm ▸ proper
  refine IsFinite.iff_isProper_and_isAffineHom.mpr ⟨IsProper.of_comp π (projection _ K),?_⟩
  rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsAffineHom)
    (fun j : Option (Fin g) => ⟨U K j,affine_U K j⟩) (ProjectiveChart.cover _ K)]
  exact aff

/-- Choose all extra forms on the given embedding, then use those same forms
on every test scheme and for the finite dominant projection. -/
theorem n6_chosen_chart_projection {K I : Type} [Field K] [Infinite K] (g : ℕ)
    (X₀ : Over (Spec (.of K))) [TopologicalSpace.NoetherianSpace X₀.left] [IrreducibleSpace X₀.left]
    (dim : topologicalKrullDim X₀.left ≤ g)
    (e : X₀.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = X₀.hom) (i : I)
    (hit : (e ⁻¹' (U K i : Set (space I K))).Nonempty) :
    ∃ v : Option (Fin g) → MvPolynomial I K, ∃ hv : ∀ j, v j ∈ grading I K 1,
      v none = X i ∧
      (∀ x : X₀.left, ∃ j, x ∈ e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)) ∧
      let D := fun j => e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)
      let r := fun j k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge
        (n6LocalRatio e (v j) (v k) (hv j) (hv k))
      ∃ f : ∀ j, (D j).toScheme ⟶ (U K j).toScheme,
        let m := fun j => f j ≫ (U K j).ι
        ∃ π : X₀.left ⟶ space (Option (Fin g)) K,
          π ≫ projection _ K = X₀.hom ∧
          (∀ j, (D j).ι ≫ π = m j) ∧
          (∀ j, π ⁻¹ᵁ U K j = D j) ∧
          π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i ∧
          (∀ j, IsAffineOpen (π ⁻¹ᵁ U K j)) ∧
          (∀ j k, (D j).toScheme.basicOpen (r j k) = (D j).ι ⁻¹ᵁ D k) ∧
          (∀ j k (T : Scheme.{0}) (t : T ⟶ (D j).toScheme) (u : T ⟶ (D k).toScheme),
            t ≫ (D j).ι = u ≫ (D k).ι →
            (∀ a, t.appTop (r j k) * u.appTop (r k a) = t.appTop (r j a)) ∧
              t ≫ m j = u ≫ m k) ∧
          (∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme),
            ∃ h : (t ≫ (D j).ι ≫ π) ⁻¹ᵁ U K j = ⊤,
              ∀ k, coord (t ≫ (D j).ι ≫ π) j h k = t.appTop (r j k)) ∧
          (IsProper X₀.hom → topologicalKrullDim X₀.left = g →
            IsFinite π ∧ IsDominant π ∧ AlgebraicGeometry.IsReduced (space (Option (Fin g)) K)) := by
  classical
  let zero := fun f : grading I K 1 =>
    (e ⁻¹' (Proj.basicOpen (grading I K) f.val : Set (space I K)))ᶜ
  let h : grading I K 1 := ⟨X i,ProjectiveChart.degree_X K i⟩
  obtain ⟨initial,_,closed,_,inter,drop⟩ := n6ChartActualDrop g dim e i hit
  have descent (Z : Set X₀.left) (hz : IsClosed Z) (hn : Z.Nonempty) :
      ∃ f, cutHeight (Z ∩ zero f) < cutHeight Z := by
    obtain ⟨f,_,hf⟩ := drop Z hz hn
    exact ⟨f,hf⟩
  obtain ⟨a,ha⟩ := n6ChooseCuts h zero inter descent g (zero h) closed initial
  let forms : Option (Fin g) → grading I K 1 := fun j => Option.elim j h a
  let v := fun j => (forms j).val
  have hv : ∀ j, v j ∈ grading I K 1 := fun j => (forms j).property
  have cov : ∀ x : X₀.left, ∃ j, x ∈ e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j) := by
    intro x
    by_cases hx : x ∈ zero h
    · obtain ⟨j,hj⟩ := ha x hx
      exact ⟨some j,not_not.mp hj⟩
    · exact ⟨none,not_not.mp hx⟩
  obtain ⟨f,π,base,loc,pre,first,aff,locus,compat,ratios⟩ :=
    n6_chart_actual_glue X₀ e he i v hv rfl cov
  refine ⟨v,hv,rfl,cov,f,π,base,loc,pre,first,aff,locus,compat,ratios,?_⟩
  intro proper eq
  have : IsFinite π := n6ChosenFinite X₀ π base aff proper
  exact ⟨inferInstance,n6ChartDominance (X := X₀.left) (g := g) π eq⟩

#print axioms n6_chosen_chart_projection
end Q484.Projection
