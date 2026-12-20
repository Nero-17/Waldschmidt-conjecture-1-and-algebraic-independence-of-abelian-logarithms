import Q484.HeightFull.RankMilneRealLattice
namespace Q484.HeightFull
open scoped PeriodPair Classical

 theorem rankMilneLatticeConjugate : RankMilneLatticeConjugate := by
  intro L
  rcases L with ⟨a,b,hi⟩
  let L : PeriodPair := ⟨a,b,hi⟩
  have hia : LinearIndependent ℝ ![star a, star b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h := Fintype.linearIndependent_iff.mp hi g (by
      simpa [Fin.sum_univ_two, Complex.real_smul] using congrArg star hg) i
    simpa using congrArg star h
  let M : PeriodPair := ⟨star a,star b,hia⟩
  have mem : ∀ z : ℂ, z ∈ M.lattice ↔ star z ∈ L.lattice := by
    intro z
    constructor
    · intro hz
      obtain ⟨m,n,h⟩ := M.mem_lattice.mp hz
      apply L.mem_lattice.mpr
      refine ⟨m,n,?_⟩
      simpa [M] using congrArg star h
    · intro hz
      obtain ⟨m,n,h⟩ := L.mem_lattice.mp hz
      apply M.mem_lattice.mpr
      refine ⟨m,n,?_⟩
      simpa [M] using congrArg star h
  let e : L.lattice ≃ M.lattice :=
    { toFun := fun z => ⟨star z.val, (mem _).mpr (by simpa using z.property)⟩
      invFun := fun z => ⟨star z.val, (mem _).mp z.property⟩
      left_inv := fun z => Subtype.ext (star_star _)
      right_inv := fun z => Subtype.ext (star_star _) }
  have he (z : L.lattice) : (e z).val = star z.val := rfl
  have sums (k : ℕ) : (∑' z : M.lattice, (z.val ^ k)⁻¹) =
      star (∑' z : L.lattice, (z.val ^ k)⁻¹) := by
    first | rw [tsum_star] | rw [← tsum_star]
    rw [← e.tsum_eq]
    apply tsum_congr
    intro z
    simp [he]
  refine ⟨M, ?_, ?_, mem⟩
  · simpa [PeriodPair.g₂, PeriodPair.G] using sums 4
  · simpa [PeriodPair.g₃, PeriodPair.G] using sums 6
#print axioms rankMilneLatticeConjugate
end Q484.HeightFull
