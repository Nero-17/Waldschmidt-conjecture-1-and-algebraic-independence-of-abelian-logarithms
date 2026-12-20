import Q484.Crystal.ExceptionNeroEvenRelation
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial
-- Reuse the private recoverGeneric proof from Q484.Curve.StackedGraph.
variable {F L ι : Type} [Field F] [Field L] [Algebra F L]

set_option maxHeartbeats 1400000 in
private theorem recoverGeneric [Finite ι] {x y : ι → L} (hx : AlgebraicIndependent F x)
    (h : ∀ i, x i ∈ IntermediateField.adjoin F (Set.range y)) :
    AlgebraicIndependent F y := by
  let E := IntermediateField.adjoin F (Set.range y)
  let v : ι → E := fun i => ⟨y i, IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩
  have he : (IntermediateField.adjoin F (Set.range v)).map E.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range v)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : L) ∈ (IntermediateField.adjoin F (Set.range v)).map E.val := by
      rw [he]; exact a.property
    obtain ⟨b,hb,hba⟩ := ha
    have hba' : b = a := E.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a,hb⟩ : IntermediateField.adjoin F (Set.range v))
  let z : ι → E := fun i => ⟨x i,h i⟩
  have hz : AlgebraicIndependent F z := AlgebraicIndependent.of_comp (x := z) E.val hx
  have hv : AlgebraicIndependent F v :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F v
      hz.lift_cardinalMk_le_trdeg).1
  exact hv.map' (f := E.val) E.val.injective

theorem neroEvenChart {s : ℕ} (B : Fin s → Frame L)
    (hi : AlgebraicIndependent F (neroEvenEntry B)) :
    AlgebraicIndependent F (chart (fun _ => true) B) := by
  apply recoverGeneric hi
  let y := chart (fun _ => true) B
  have mem (t : Fin s × Fin 3) : y t ∈ IntermediateField.adjoin F (Set.range y) :=
    IntermediateField.subset_adjoin F _ (Set.mem_range_self t)
  rintro ⟨i,j⟩
  have h : neroEvenEntry B (i,j) = y (i,0) * y (i,j) := by fin_cases j <;> rfl
  rw [h]
  exact (IntermediateField.adjoin F (Set.range y)).mul_mem (mem _) (mem _)

theorem neroEvenKernel [Infinite L] {s : ℕ} (B : Fin s → Frame L)
    (hd : ∀ i, (B i).det = 1) (hi : AlgebraicIndependent F (neroEvenEntry B))
    (p : MvPolynomial (Slots (Fin s)) F) :
    aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ := Fin s) F)) :=
  many_kernel hd (neroEvenChart B hi) p

#print axioms neroEvenChart
#print axioms neroEvenKernel
end Q484.Crystal

