import JMapSevenN6SectionClosedImmersion
import JMapSevenN6NonzeroSectionChart
import JMapSevenN6ChosenChartProjection

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The specified section determines the first chart of the finite projection.
All chart ratios refer to the same closed immersion. -/
theorem n6SectionFiniteProjection {K I : Type} [Field K] [Infinite K] [Finite I] (g : ℕ)
    (X₀ : Over (Spec (.of K))) [TopologicalSpace.NoetherianSpace X₀.left]
    [IrreducibleSpace X₀.left] [AlgebraicGeometry.IsReduced X₀.left]
    (proper : IsProper X₀.hom) (dim : topologicalKrullDim X₀.left = g)
    (L : X₀.left.Modules) (t : I → Γ(L,⊤))
    (gen : ∀ x : X₀.left, ∃ W : X₀.left.Opens, x ∈ W ∧ ∃ h : Γ(L,⊤),
      W ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h W ∈
        Submodule.span Γ(X₀.left,W) (Set.range (fun j => n6SectionValue L (t j) W)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective X₀
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j))
    (i : I) (hi : t i ≠ 0) :
    ∃ e : X₀.left ⟶ space I K, IsClosedImmersion e ∧ e ≫ projection I K = X₀.hom ∧
    (∀ j, ∃ hd : e ⁻¹ᵁ U K j = n6SectionStalkOpen L (t j), ∀ k,
      e.appLE (U K j) (n6SectionStalkOpen L (t j)) hd.ge
        (sectionEquiv K j (ratio K j k)) = n6SectionRatio L t j k) ∧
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
          IsFinite π ∧ IsDominant π ∧
          AlgebraicGeometry.IsReduced (space (Option (Fin g)) K) ∧
          π ⁻¹ᵁ U K none = n6SectionStalkOpen L (t i) ∧
          Dense ((π ⁻¹ᵁ U K none : X₀.left.Opens) : Set X₀.left) := by
  classical
  obtain ⟨e,closed,he,charts⟩ := n6SectionClosedImmersion X₀.hom L t gen aff surj
  letI : IsClosedImmersion e := closed
  have cover := (n6SectionGeneratingCover L t gen).1
  obtain ⟨_,hit,dense⟩ := n6NonzeroSectionChart L (t i)
    (fun j => n6SectionStalkOpen L (t j)) t cover (fun _ => le_rfl)
  obtain ⟨firstChart,_⟩ := charts i
  have meets : (e ⁻¹' (U K i : Set (space I K))).Nonempty := by
    change ((e ⁻¹ᵁ U K i : X₀.left.Opens) : Set X₀.left).Nonempty
    rw [firstChart]
    exact hit hi
  obtain ⟨v,hv,hzero,allCharts,f,π,hπ,legs,pre,first,affine,opens,glue,frames,finish⟩ :=
    n6_chosen_chart_projection g X₀ dim.le e he i meets
  obtain ⟨finite,dominant,reduced⟩ := finish proper dim
  have eq := first.trans firstChart
  refine ⟨e,closed,he,charts,v,hv,hzero,allCharts,f,π,hπ,legs,pre,first,affine,opens,
    glue,frames,finite,dominant,reduced,eq,?_⟩
  rw [eq]
  exact dense hi

#print axioms n6SectionFiniteProjection
end Q484.Projection
