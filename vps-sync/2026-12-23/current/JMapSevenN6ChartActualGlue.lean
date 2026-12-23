import JMapSevenN6ChartLocalLinearRatios
import JMapSevenN6ChartRatioValue
import JMapSevenN6ChartRatioOverlap

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 6000000

/-- The local maps and all their test-scheme frames come from the given
linear forms. Compatibility is deduced on the common source of two tests. -/
theorem n6_chart_actual_glue {K I : Type} [Field K] {g : ℕ}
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
        π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i ∧
        (∀ j, IsAffineOpen (π ⁻¹ᵁ U K j)) ∧
        (∀ j k, (D j).toScheme.basicOpen (r j k) = (D j).ι ⁻¹ᵁ D k) ∧
        (∀ j k (T : Scheme.{0}) (t : T ⟶ (D j).toScheme) (u : T ⟶ (D k).toScheme),
          t ≫ (D j).ι = u ≫ (D k).ι →
          (∀ a, t.appTop (r j k) * u.appTop (r k a) = t.appTop (r j a)) ∧
            t ≫ m j = u ≫ m k) ∧
        ∀ j (T : Scheme.{0}) (t : T ⟶ (D j).toScheme),
          ∃ h : (t ≫ (D j).ι ≫ π) ⁻¹ᵁ U K j = ⊤,
            ∀ k, coord (t ≫ (D j).ι ≫ π) j h k = t.appTop (r j k) := by
  intro D r
  obtain ⟨value,f,data⟩ := n6_chart_ratio_value e v hv
  refine ⟨f,?_⟩
  intro m
  have base (j) : m j ≫ projection _ K = (D j).ι ≫ X₀.hom := by
    rw [← he]
    exact data.1 j
  obtain ⟨first,covered,locus,opens,compat⟩ :=
    n6_chart_ratio_overlap X₀ e i v (fun j => hv j) h0 D (fun _ => rfl)
      cover r value m base data.2
  have cov : iSup D = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr (covered x)
  obtain ⟨π,hπ⟩ := Veronese.glue D cov m
    (fun j k T t u h => (compat j k T t u h).2)
  have pre (k) : π ⁻¹ᵁ U K k = D k := by
    symm
    apply Veronese.preimage_eq D cov
    intro j
    rw [hπ,opens]
  refine ⟨π,?_,hπ,pre,(pre none).trans first,?_,locus,compat,?_⟩
  · apply Veronese.hom_ext D cov
    intro j
    rw [← Category.assoc,hπ,base]
  · intro j
    rw [pre]
    exact (Proj.isAffineOpen_basicOpen (grading I K) (v j) (hv j) (by decide)).preimage e
  · intro j T t
    rw [hπ]
    exact data.2 j T t

#print axioms n6_chart_actual_glue
end Q484.Projection
