import Q484.Projection.ProjectiveChart

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem n6ChartComponentAvoidance {K I : Type} [Field K] [Infinite K]
    {X : Scheme} [NoetherianSpace X] (e : X ⟶ space I K) [IsClosedImmersion e]
    (i : I) (Z : Set X) (_closed : IsClosed Z) :
    (irreducibleComponents Z).Finite ∧
    ∃ f : grading I K 1, (Z = ∅ → f.val = MvPolynomial.X i) ∧
      ∀ C ∈ irreducibleComponents Z, ∃ x ∈ C,
        e (x : X) ∈ Proj.basicOpen (grading I K) f.val := by
  classical
  have fin : (irreducibleComponents Z).Finite := NoetherianSpace.finite_irreducibleComponents
  refine ⟨fin, ?_⟩
  by_cases empty : Z = ∅
  · refine ⟨⟨MvPolynomial.X i, degree_X K i⟩, fun _ => rfl, ?_⟩
    intro C hC
    obtain ⟨x,_⟩ := hC.1.1
    exact ((show Z.Nonempty from ⟨x.val,x.property⟩).ne_empty empty).elim
  letI : Finite (↥(irreducibleComponents Z)) := fin.to_subtype
  let vanish (C : ↥(irreducibleComponents Z)) : Submodule K (grading I K 1) :=
    ⨅ x : ↥C.val,
      ((e (x.val.val)).asHomogeneousIdeal.toIdeal.restrictScalars K).comap
        (grading I K 1).subtype
  have proper (C : ↥(irreducibleComponents Z)) : vanish C ≠ ⊤ := by
    obtain ⟨x,hx⟩ := C.property.1.1
    have hxU : e x.val ∈ ⨆ j : I, U K j := by rw [cover]; trivial
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
    intro top
    have hm : (⟨MvPolynomial.X j,degree_X K j⟩ : grading I K 1) ∈ vanish C := by
      rw [top]; trivial
    exact (Proj.mem_basicOpen _ _ _).mp hj
      ((Submodule.mem_iInf _).mp hm (⟨x,hx⟩ : ↥C.val))
  have avoid : ∃ f : grading I K 1, ∀ C, f ∉ vanish C := by
    by_contra! bad
    have covers : (⋃ C, (vanish C : Set (grading I K 1))) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro f
      obtain ⟨C,hC⟩ := bad f
      exact Set.mem_iUnion.mpr ⟨C,hC⟩
    obtain ⟨C,hC⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := vanish) covers
    exact proper C hC
  obtain ⟨f,hf⟩ := avoid
  refine ⟨f,fun h => (empty h).elim,?_⟩
  intro C hC
  by_contra! h
  apply hf ⟨C,hC⟩
  apply (Submodule.mem_iInf _).mpr
  intro x
  exact not_not.mp (fun hn => h x.val x.property ((Proj.mem_basicOpen _ _ _).mpr hn))

#print axioms n6ChartComponentAvoidance
end Q484.Projection.ProjectiveChart
