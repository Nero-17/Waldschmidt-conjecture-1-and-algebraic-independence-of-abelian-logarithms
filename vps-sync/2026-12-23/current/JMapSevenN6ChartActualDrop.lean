import JMapSevenN6ChartComponentAvoidance
import JMapSevenN6ChartHyperplaneDrop

open AlgebraicGeometry CategoryTheory TopologicalSpace Q484.N6SectionChoice
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem n6ChartActualDrop {K I : Type} [Field K] [Infinite K]
    {X : Scheme} [NoetherianSpace X] [IrreducibleSpace X]
    (g : ℕ) (dim : topologicalKrullDim X ≤ g)
    (e : X ⟶ space I K) [IsClosedImmersion e] (i : I)
    (hit : (e ⁻¹' (U K i : Set (space I K))).Nonempty) :
    let zero := fun f : grading I K 1 =>
      (e ⁻¹' (Proj.basicOpen (grading I K) f.val : Set (space I K)))ᶜ
    let h : grading I K 1 := ⟨MvPolynomial.X i, degree_X K i⟩
    cutHeight (zero h) ≤ g ∧ (g = 0 → zero h = ∅) ∧
    IsClosed (zero h) ∧ (∀ f, IsClosed (zero f)) ∧
    (∀ Z : Set X, IsClosed Z → ∀ f, IsClosed (Z ∩ zero f)) ∧
    ∀ Z : Set X, IsClosed Z → Z.Nonempty →
      ∃ f : grading I K 1,
        (∀ T ∈ irreducibleComponents Z, ¬ T ⊆ (Subtype.val : Z → X) ⁻¹' zero f) ∧
        cutHeight (Z ∩ zero f) < cutHeight Z := by
  intro zero h
  have closed (f : grading I K 1) : IsClosed (zero f) :=
    ((Proj.basicOpen (grading I K) f.val).isOpen.preimage e.continuous).isClosed_compl
  obtain ⟨x,hx⟩ := hit
  have proper : ∃ x, x ∉ zero h := ⟨x,fun hmem => hmem hx⟩
  obtain ⟨initial,empty⟩ := n6ChartInitialHeight g dim (zero h) (closed h) proper
  refine ⟨initial,empty,closed h,closed,fun Z hZ f => hZ.inter (closed f),?_⟩
  intro Z hZ hn
  obtain ⟨_,f,_,hf⟩ := n6ChartComponentAvoidance e i Z hZ
  have avoid : ∀ T ∈ irreducibleComponents Z, ¬ T ⊆ (Subtype.val : Z → X) ⁻¹' zero f := by
    intro T hT sub
    obtain ⟨y,hy,hitY⟩ := hf T hT
    exact (sub hy) hitY
  exact ⟨f,avoid,n6ChartHyperplaneDrop g dim Z (zero f) hn (closed f) avoid⟩

#print axioms n6ChartActualDrop
end Q484.Projection.ProjectiveChart
