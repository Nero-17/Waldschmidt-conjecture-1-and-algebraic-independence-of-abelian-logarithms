import Q484.HeightComplex.MarkedWpBound
import Q484.HeightFull.VectorArchWp
namespace Q484.Height.FW
open Q484.HeightFull Topology

theorem markedWpGlobal (P : Periods) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ z : ℂ,
      (∀ k, r ≤ ‖z - period P k‖) → ‖wp P z‖ ≤ C/r^2 := by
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
  apply markedWpBound P
  · intro k z _
    rw [eq]
    exact L.weierstrassP_add_coe z ⟨_,L.mem_lattice.mpr ⟨k.1,k.2,rfl⟩⟩
  · intro z hz
    rw [eq]
    apply L.differentiableOn_weierstrassP.analyticAt
    apply L.isClosed_lattice.isOpen_compl.mem_nhds
    intro hm
    obtain ⟨m,n,h⟩ := L.mem_lattice.mp hm
    exact hz (m,n) h.symm
  · have hc : ContinuousAt (fun z : ℂ => z^2 * L.weierstrassPExcept 0 z + 1) 0 :=
      ((continuousAt_id.pow 2).mul ((L.differentiableOn_weierstrassPExcept 0).differentiableAt
        (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt).add continuousAt_const
    obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
      (hc.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)^2 * L.weierstrassPExcept 0 0 + 1‖ < 2 by simp)))
    refine ⟨ε,2,hε,?_⟩
    intro w hw hw'
    have bound : ‖w^2 * L.weierstrassPExcept 0 w + 1‖ < 2 := h (by simpa using hw')
    rw [eq,← L.weierstrassPExcept_add 0]
    simpa [mul_add,hw] using bound.le
#print axioms markedWpGlobal
end Q484.Height.FW
