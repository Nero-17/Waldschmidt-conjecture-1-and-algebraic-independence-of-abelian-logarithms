import Q484.HeightComplex.MarkedChartZeta
import Q484.HeightFull.VectorArchWp
namespace Q484.Height.FW
open Q484.HeightFull Q484.HeightFull.MarkedArchClassical

private theorem pair_indep (P : Periods) : LinearIndependent ℝ ![P.a,P.b] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h := P.independent (g 0) (g 1) (by
    simpa [Fin.sum_univ_two,Complex.real_smul] using hg)
  fin_cases i
  · exact h.1
  · exact h.2

theorem markedPeriodClosed (P : Periods) : IsClosed (Set.range (period P)) := by
  let L : PeriodPair := ⟨P.a,P.b,pair_indep P⟩
  have eq : Set.range (period P) = (L.lattice : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact L.mem_lattice.mpr ⟨k.1,k.2,rfl⟩
    · intro hx
      obtain ⟨m,n,h⟩ := L.mem_lattice.mp hx
      exact ⟨(m,n),h⟩
  rw [eq]
  exact L.isClosed_lattice

theorem markedZetaRegular (P : Periods) (h : classicalZetaDerivative) :
    ∀ x, (∀ k, x ≠ period P k) → AnalyticAt ℂ (zeta P) x := by
  intro x hx
  have hd : DifferentiableOn ℂ (zeta P) (Set.range (period P))ᶜ :=
    fun y hy => (h P y (fun k e => hy ⟨k,e.symm⟩)).differentiableAt.differentiableWithinAt
  apply hd.analyticAt
  apply (markedPeriodClosed P).isOpen_compl.mem_nhds
  rintro ⟨k,rfl⟩
  exact hx k rfl

theorem markedZetaQuasi (P : Periods) (h : classicalZetaDerivative) :
    ∀ k, ∃ c, ∀ x, (∀ j, x ≠ period P j) →
      zeta P (x - period P k) = zeta P x + c := by
  intro k
  let L : PeriodPair := ⟨P.a,P.b,pair_indep P⟩
  have eq : wp P = L.weierstrassP := (vectorArchWp P.a P.b (pair_indep P)).symm
  have per (x : ℂ) : wp P (x - period P k) = wp P x := by
    rw [eq,sub_eq_add_neg]
    exact L.weierstrassP_add_coe x ⟨_, L.lattice.neg_mem (L.mem_lattice.mpr ⟨k.1,k.2,rfl⟩)⟩
  let f := fun x => zeta P (x - period P k) - zeta P x
  have hd (x : ℂ) (hx : x ∈ (Set.range (period P))ᶜ) : HasDerivAt f 0 x := by
    have hn (j) : x - period P k ≠ period P j := by
      intro he
      apply hx
      refine ⟨j+k,?_⟩
      rw [sub_eq_iff_eq_add.mp he]
      simp [period]
      <;> ring
    have ht : HasDerivAt (fun y => y - period P k) 1 x := (hasDerivAt_id' x).sub_const _
    have hh : HasDerivAt (zeta P) (-wp P (x - period P k)) ((fun y => y - period P k) x) :=
      h P (x - period P k) hn
    have ha := hh.comp (h := fun y => y - period P k) x ht
    simpa only [f,Function.comp_def,per,mul_one,sub_self] using
      ha.sub (h P x (fun j e => hx ⟨j,e.symm⟩))
  obtain ⟨c,hc⟩ := (markedPeriodClosed P).isOpen_compl.exists_is_const_of_deriv_eq_zero
    ((Set.countable_range (period P)).isConnected_compl_of_one_lt_rank (by simp)).2
    (f := f) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (hd x hx).deriv)
  refine ⟨c,fun x hx => ?_⟩
  rw [add_comm]
  apply sub_eq_iff_eq_add.mp
  apply hc x
  rintro ⟨j,rfl⟩
  exact hx j rfl
#print axioms markedZetaRegular
#print axioms markedZetaQuasi
end Q484.Height.FW
