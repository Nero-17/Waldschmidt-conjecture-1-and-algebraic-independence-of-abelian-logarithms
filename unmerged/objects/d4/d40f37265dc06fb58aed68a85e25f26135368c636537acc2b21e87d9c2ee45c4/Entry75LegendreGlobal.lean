import Q484.JointCrystal.Entry75AnalyticHalf
import Q484.HeightComplex.MarkedArchLegendre
import Q484.HeightFull.VectorArchWp
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightFull Q484.HeightFull.MarkedArchClassical
set_option maxHeartbeats 1400000

theorem entry75LegendreGlobal : classicalLegendreRelation := by
  intro P orient
  have hi : LinearIndependent ℝ ![P.a,P.b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h := P.independent (g 0) (g 1) (by
      simpa [Fin.sum_univ_two,Complex.real_smul] using hg)
    fin_cases i
    · exact h.1
    · exact h.2
  let L : PeriodPair := ⟨P.a,P.b,hi⟩
  let Λ := vectorLatticeMap P.a P.b
  have inj : Function.Injective Λ := vectorLatticeMap_injective P.a P.b hi
  have periods : Set.range Λ = (L.lattice : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      exact L.mem_lattice.mpr ⟨k.1,k.2,rfl⟩
    · intro h
      obtain ⟨m,n,he⟩ := L.mem_lattice.mp h
      exact ⟨(m,n),he⟩
  let exp := QuotientAddGroup.mk' L.lattice.toAddSubgroup
  have exactness (z : ℂ) : exp z = 0 ↔ z ∈ Set.range Λ := by
    rw [periods]
    exact QuotientAddGroup.eq_zero_iff z
  have period (k : ℤ × ℤ) : FW.period P k = Λ k := rfl
  let e : (ℤ × ℤ) ≃ L.lattice := Equiv.ofBijective
    (fun k => ⟨Λ k, by change Λ k ∈ (L.lattice : Set ℂ); rw [← periods]; exact ⟨k,rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),by
      intro w
      obtain ⟨k,hk⟩ := show w.val ∈ Set.range Λ by rw [periods]; exact w.property
      exact ⟨k,Subtype.ext hk⟩⟩
  have hz (z : ℂ) : FW.zeta P z = tracePeriodZeta L z := by
    have hs : HasSum (fun k => -traceNegativeZetaTerm (e k).val z) (tracePeriodZeta L z) :=
      by
        have h : HasSum (fun w : L.lattice => traceNegativeZetaTerm w.val z)
            (∑' w : L.lattice, traceNegativeZetaTerm w.val z) := (trace_negative_zeta_sum L).hasSum
        exact (e.hasSum_iff (f := fun w : L.lattice => -traceNegativeZetaTerm w.val z)).mpr h.neg
    unfold FW.zeta
    symm
    rw [← sub_eq_iff_eq_add']
    symm
    apply HasSum.tsum_eq
    refine (hs.sub (hasSum_ite_eq (0 : ℤ × ℤ) (1 / z))).congr_fun ?_
    intro k
    symm
    change -traceNegativeZetaTerm (Λ k) z - _ = _
    by_cases h : k = 0
    · simp [h, traceNegativeZetaTerm, one_div]
    · simp [h,period,traceNegativeZetaTerm,one_div] <;> ring
  have ha : Λ (1,0) = P.a := by simp [Λ,vectorLatticeMap]
  have hb : Λ (0,1) = P.b := by simp [Λ,vectorLatticeMap]
  have h := entry75AnalyticHalf exp Λ inj exactness L periods (by rwa [ha,hb])
  simpa only [hz,ha,hb] using h

#print axioms entry75LegendreGlobal
end Q484.JointCrystal
