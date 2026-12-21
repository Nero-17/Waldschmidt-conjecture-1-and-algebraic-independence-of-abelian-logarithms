import JATreeDichotomy
import JTreeDivision

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem abel_curve_geometric_closed_division
    {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]
    {A : AbelianVariety k} (milne : A.MilneFiniteFlat)
    {E : Type} [AddCommGroup E] (b : A.pointsOver F ≃+ E)
    {X Y V K : Type*} [AddCommGroup Y] [AddCommGroup V]
    [Field K] [Module K V] [CharZero K]
    [TopologicalSpace X] [PreirreducibleSpace X] [TopologicalSpace Y] [T1Space Y]
    (Γ : AddSubgroup E) (f : X → E)
    (q : E →+ Y) (onto : Function.Surjective q) (L : E →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (o : X) {g : ℕ}
    (abel : Function.Surjective (fun D : Fin g → X => ∑ i, (f (D i) - f o)))
    (hc : Continuous (q ∘ f)) (hclosed : IsClosed (Set.range (q ∘ f)))
    (hfinite : ∀ s : Set Y, IsClosed s → s ≠ Set.univ → s.Finite)
    {p : ℕ} (hp : 0 < p) (branch : ∃ y : Y, y ≠ 0 ∧ p • y = 0) :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite :=
  abel_curve_geometric_division milne b Γ f q onto L kernel o abel
    (tree_curve_dichotomy (q ∘ f) o hc hclosed hfinite) hp branch

end Q484.Curve
