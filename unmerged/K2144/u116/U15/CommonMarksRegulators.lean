import Q484.Signed.MarkedField
import Q484.Height.Regulator
import Q484.Signed.CommonMultiple

namespace Q484.Signed
open IntermediateField

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def commonMarkField (K : Type*) [Field K] [Algebra K L]
    (q t : ι → L) (g : Sym2 ι → L) : IntermediateField K L :=
  adjoin K (Set.range q ∪ Set.range t ∪ Set.range g)

theorem commonMarksRegulators (q t : ι → L) (g : Sym2 ι → L)
    (h : Sym2 ι → L) (hind : AlgebraicIndependent K (Sum.elim q h))
    {A B u x y : L} (hu : u ≠ 0) (hxy : x ≠ y)
    (huK : u ∈ commonMarkField K q t g) (hx : x ∈ commonMarkField K q t g)
    (hy : y ∈ commonMarkField K q t g)
    (hh : ∀ i, h i ∈ commonMarkField K q t g)
    (hi : AlgebraicIndependent (commonMarkField K q t g)
      (fun i : Bool => if i then B else A)) :
    let M := Matrix.of fun i j => h s(i,j)
    let b := dotProduct q (M.adjugate.mulVec q)
    let F := commonMarkField K q t g
    b ≠ 0 ∧ adjoin F {regulatorValue M.det b u A B x, regulatorValue M.det b u A B y} =
      adjoin F {A, B} ∧ AlgebraicIndependent F (fun i : Bool =>
        if i then regulatorValue M.det b u A B y else regulatorValue M.det b u A B x) := by
  intro M b F
  have hb : b ≠ 0 := by
    have ht : Transcendental K b := (Q484.Height.regulator_independent K q h hind).transcendental true
    intro e
    rw [e] at ht
    exact ht (isAlgebraic_zero (R := K))
  have hB : B ≠ 0 := by
    have ht : Transcendental F B := hi.transcendental true
    intro e
    rw [e] at ht
    exact ht (isAlgebraic_zero (R := F))
  have hq (i : ι) : q i ∈ F :=
    IntermediateField.subset_adjoin K _ (Or.inl (Or.inl (Set.mem_range_self i)))
  have base (z : L) (hz : z ∈ F) : z ∈ (⊥ : IntermediateField F L) :=
    (⊥ : IntermediateField F L).algebraMap_mem (⟨z,hz⟩ : F)
  have detmem (N : Matrix ι ι L) (hn : ∀ i j, N i j ∈ F) : N.det ∈ F := by
    let D : Matrix ι ι F := Matrix.of fun i j => ⟨N i j, hn i j⟩
    have eq : F.val D.det = N.det := by
      rw [AlgHom.map_det]
      rfl
    rw [← eq]
    exact D.det.property
  have hd : M.det ∈ F := detmem M (fun i j => hh s(i,j))
  have he := Q484.Height.pencil_det M q 1
  rw [one_smul, one_mul] at he
  have hp := detmem (M + Matrix.vecMulVec q q)
    (fun i j => F.add_mem (hh s(i,j)) (F.mul_mem (hq i) (hq j)))
  rw [he] at hp
  have hbm : b ∈ F := by
    have hsub := F.sub_mem hp hd
    rw [add_sub_cancel_left] at hsub
    exact hsub
  exact ⟨hb, signed_field_eq (base _ hd) (base _ hbm) (base _ huK) (base _ hx)
    (base _ hy) hu hb hB hxy, regulators_over_marks (base _ hd) (base _ hbm)
    (base _ huK) (base _ hx) (base _ hy) hu hb hB hxy hi⟩

end Q484.Signed
