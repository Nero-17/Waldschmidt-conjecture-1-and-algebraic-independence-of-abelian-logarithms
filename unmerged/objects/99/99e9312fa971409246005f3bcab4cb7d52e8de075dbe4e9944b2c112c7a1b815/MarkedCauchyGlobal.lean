import Q484.HeightComplex.MarkedCauchyDisc
import Q484.HeightComplex.MarkedWpGlobal
namespace Q484.Height.FW
open Q484.HeightFull
theorem markedLaurentCauchy (P : Periods) (S : Finset ℂ) : LaurentCauchy P S := by
  refine laurentCauchy_of_wp S ?_ (markedWpGlobal P)
  have hi : LinearIndependent ℝ ![P.a,P.b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h := P.independent (g 0) (g 1) (by
      simpa [Fin.sum_univ_two,Complex.real_smul] using hg)
    fin_cases i
    · exact h.1
    · exact h.2
  let L : PeriodPair := ⟨P.a,P.b,hi⟩
  have eq : wp P = L.weierstrassP := (vectorArchWp P.a P.b hi).symm
  intro z hz
  rw [eq]
  apply L.differentiableOn_weierstrassP.analyticAt
  apply L.isClosed_lattice.isOpen_compl.mem_nhds
  intro hm
  obtain ⟨m,n,h⟩ := L.mem_lattice.mp hm
  exact hz (m,n) h.symm
#print axioms markedLaurentCauchy
end Q484.Height.FW
