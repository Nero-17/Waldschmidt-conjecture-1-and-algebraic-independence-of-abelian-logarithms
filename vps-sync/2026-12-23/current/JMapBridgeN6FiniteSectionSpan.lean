import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace Q484.PackSeven

/- N6Kodaira, TeX 854. For the algebraize argument of n6CoreGeometricOperator,
instantiate U with the real completion, Sec with the original section space,
value with its evaluation map, σ and s with the finite section family and
its images. The representative relation must supply zeroRep, addRep, smulRep
and basisRep. The geometric projection or regularity argument must still put
the graph kernel in the closure of the span. Closedness below then gives
membership, and the last clause supplies the section on that very family. -/
theorem n6FiniteSectionSpan {X Sec U : Type*} [AddCommGroup Sec] [Module ℝ Sec]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
    (σ : Fin m → Sec) (s : Fin m → U) (value : Sec →ₗ[ℝ] (X → ℂ))
    (Rep : U → (X → ℂ) → Prop)
    (zeroRep : Rep 0 0)
    (addRep : ∀ u v f g, Rep u f → Rep v g → Rep (u+v) (f+g))
    (smulRep : ∀ (a : ℝ) u f, Rep u f → Rep (a • u) (a • f))
    (basisRep : ∀ i, Rep (s i) (value (σ i))) :
    let L := Submodule.span ℝ (Set.range s)
    IsClosed (L : Set U) ∧
    (∀ u ∈ L, ∃ c : Fin m → ℝ,
      (∑ i, c i • s i) = u ∧
      value (∑ i, c i • σ i) = ∑ i, c i • value (σ i) ∧
      Rep u (value (∑ i, c i • σ i))) ∧
    (∀ u ∈ L, ∃ sec : Sec, Rep u (value sec)) ∧
    ∀ u ∈ closure (L : Set U), ∃ sec : Sec, Rep u (value sec) := by
  intro L
  letI : Module.Finite ℝ L := Module.Finite.span_of_finite ℝ (Set.finite_range s)
  have closed : IsClosed (L : Set U) := L.isClosed_of_finiteDimensional
  have combine (c : Fin m → ℝ) (T : Finset (Fin m)) :
      Rep (∑ i ∈ T, c i • s i) (∑ i ∈ T, c i • value (σ i)) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zeroRep
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact addRep _ _ _ _ (smulRep (c i) _ _ (basisRep i)) ih
  have coords (u : U) (hu : u ∈ L) : ∃ c : Fin m → ℝ,
      (∑ i, c i • s i) = u ∧
      value (∑ i, c i • σ i) = ∑ i, c i • value (σ i) ∧
      Rep u (value (∑ i, c i • σ i)) := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    have ev : value (∑ i, c i • σ i) = ∑ i, c i • value (σ i) := by
      simp only [map_sum, map_smul]
    refine ⟨c,hc,ev,?_⟩
    rw [← hc,ev]
    exact combine c Finset.univ
  have rep (u : U) (hu : u ∈ L) : ∃ sec : Sec, Rep u (value sec) := by
    obtain ⟨c,_,_,hc⟩ := coords u hu
    exact ⟨∑ i, c i • σ i,hc⟩
  refine ⟨closed,coords,rep,?_⟩
  rw [closed.closure_eq]
  exact rep

#print axioms n6FiniteSectionSpan
end Q484.PackSeven
