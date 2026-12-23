import Q484Recovery014
import Q484.Local.Distance

open Q484.Main Q484.Geometry
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R]

private theorem n7PaddedGenerators (J : Ideal R) (hJ : J.FG) :
    ∃ (k : ℕ) (q : Fin (k+1) → R), Ideal.span (Set.range q) = J := by
  obtain ⟨k,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  refine ⟨k,Fin.cons 0 s,?_⟩
  rw [Fin.range_cons,Ideal.span_insert_zero]
  exact hs

private theorem n7UniqueQuotient {S : Type} [CommRing S] (f : R →+* S) (J : Ideal R) :
    (∃! g : R ⧸ J →+* S, g.comp (Ideal.Quotient.mk J) = f) ↔ J ≤ RingHom.ker f := by
  constructor
  · rintro ⟨g,hg,_⟩ x hx
    change f x = 0
    rw [← hg,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro h
    have vanish : ∀ x ∈ J, f x = 0 := fun _ hx => h hx
    refine ⟨Ideal.Quotient.lift J f vanish,Ideal.Quotient.lift_comp_mk J f vanish,?_⟩
    intro g hg
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.lift_mk]
    exact DFunLike.congr_fun hg x

theorem n7ReductionQuotientIff (F : R →+* valuationSubring p L)
    (J : Ideal R) (hJ : J.FG) (ε : ℝ) (hε : 0 < ε) :
    let D := Q484.Local.reductionIdeal (valuationSubring p L) (fun a => a.property)
      (local_norm p L).2.1 ε hε
    let Fε := (Ideal.Quotient.mk D).comp F
    ((∃! g : R ⧸ J →+* (↥(valuationSubring p L) ⧸ D),
      g.comp (Ideal.Quotient.mk J) = Fε) ↔ J ≤ RingHom.ker Fε) ∧
    (J ≤ RingHom.ker Fε ↔ n7_reduction_sup F J < ε) := by
  intro D Fε
  refine ⟨n7UniqueQuotient Fε J,?_⟩
  obtain ⟨k,q,hq⟩ := n7PaddedGenerators J hJ
  have ker (x : R) : x ∈ RingHom.ker Fε ↔ ‖(F x : L)‖ < ε := by
    change Ideal.Quotient.mk D (F x) = 0 ↔ F x ∈ D
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [n7_reduction_normalized,n7_distance_max F J q hq]
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => ‖(F (q i) : L)‖)
    rw [eq]
    apply (ker _).mp
    apply h
    rw [← hq]
    exact Ideal.subset_span (Set.mem_range_self i)
  · intro h
    rw [← hq]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (ker _).mpr ((Finset.le_sup' (fun i => ‖(F (q i) : L)‖)
      (Finset.mem_univ i)).trans_lt h)

theorem n7ReductionQuotientRadius (F : R →+* valuationSubring p L)
    (J : Ideal R) (hJ : J.FG) :
    sInf (insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧
      let D := Q484.Local.reductionIdeal (valuationSubring p L) (fun a => a.property)
        (local_norm p L).2.1 ε hε
      ∃! g : R ⧸ J →+* (↥(valuationSubring p L) ⧸ D),
        g.comp (Ideal.Quotient.mk J) = (Ideal.Quotient.mk D).comp F}) =
      n7_reduction_sup F J := by
  obtain ⟨k,q,hq⟩ := n7PaddedGenerators J hJ
  obtain ⟨lo,hi⟩ := n7_reduction_range F J q hq
  let S := insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧
    let D := Q484.Local.reductionIdeal (valuationSubring p L) (fun a => a.property)
      (local_norm p L).2.1 ε hε
    ∃! g : R ⧸ J →+* (↥(valuationSubring p L) ⧸ D),
      g.comp (Ideal.Quotient.mk J) = (Ideal.Quotient.mk D).comp F}
  change sInf S = _
  have top : (1 : ℝ) ∈ S := Set.mem_insert _ _
  have lower : ∀ ε ∈ S, n7_reduction_sup F J ≤ ε := by
    rintro ε (rfl | ⟨hp,_,hg⟩)
    · exact hi
    · obtain ⟨factor,strict⟩ := n7ReductionQuotientIff F J hJ ε hp
      exact (strict.mp (factor.mp hg)).le
  have bd : BddBelow S := ⟨n7_reduction_sup F J,fun {_} h => lower _ h⟩
  refine le_antisymm ?_ (le_csInf ⟨1,top⟩ lower)
  by_contra! h
  obtain ⟨ε,hs,ht⟩ := exists_between h
  have hp := lo.trans_lt hs
  obtain ⟨factor,strict⟩ := n7ReductionQuotientIff F J hJ ε hp
  have mem : ε ∈ S :=
    Or.inr ⟨hp,ht.le.trans (csInf_le bd top),factor.mpr (strict.mpr hs)⟩
  exact ht.not_ge (csInf_le bd mem)

#print axioms n7ReductionQuotientIff
#print axioms n7ReductionQuotientRadius
end
end Q484.PackSeven
