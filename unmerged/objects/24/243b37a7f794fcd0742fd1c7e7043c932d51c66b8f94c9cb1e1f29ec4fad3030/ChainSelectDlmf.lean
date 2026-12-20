import Q484.HeightComplex.MarkedDlmfZeta
import Q484.HeightFull.VectorArchWp
import Q484.Crystal.TracePeriodPrimitive
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightFull Q484.HeightFull.MarkedArchClassical
set_option maxHeartbeats 1600000

theorem chainSelectDlmf : DlmfZetaPrime := by
  intro a b ha _ hor z hz
  have hi : LinearIndependent ℝ ![2*a,2*b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h i
    have eq : (g 0 : ℂ) * (2*a) + (g 1 : ℂ) * (2*b) = 0 := by
      simpa [Fin.sum_univ_two,Complex.real_smul] using h
    have eq' : (g 0 : ℂ) + (g 1 : ℂ) * (b/a) = 0 := by
      apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) ha)
      rw [zero_mul,add_mul,mul_assoc,show b/a*(2*a) = 2*b by field_simp]
      exact eq
    have h1 : g 1 = 0 := by
      have him := congrArg Complex.im eq'
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        zero_mul,add_zero,zero_add,Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_right hor.ne'
    have h0 : g 0 = 0 := by simpa [h1] using eq'
    fin_cases i
    · exact h0
    · exact h1
  let L : PeriodPair := ⟨2*a,2*b,hi⟩
  let Λ := vectorLatticeMap (2*a) (2*b)
  have inj : Function.Injective Λ := vectorLatticeMap_injective _ _ hi
  have period (k : ℤ × ℤ) : dlmfPoint a b k = Λ k := by
    change 2*k.1*a + 2*k.2*b = (k.1:ℂ)*(2*a) + (k.2:ℂ)*(2*b)
    ring
  let e : (ℤ × ℤ) ≃ L.lattice := Equiv.ofBijective
    (fun k => ⟨Λ k, L.mem_lattice.mpr ⟨k.1,k.2,rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),by
      intro w
      obtain ⟨m,n,h⟩ := L.mem_lattice.mp w.property
      exact ⟨(m,n),Subtype.ext h⟩⟩
  have avoid : z ∉ L.lattice := by
    intro h
    obtain ⟨m,n,he⟩ := L.mem_lattice.mp h
    apply hz (m,n)
    rw [period]
    exact he.symm
  have eqζ : dlmfZeta a b = tracePeriodZeta L := by
    funext w
    have hs : HasSum (fun k => -traceNegativeZetaTerm (e k).val w) (tracePeriodZeta L w) := by
      have h : HasSum (fun l : L.lattice => traceNegativeZetaTerm l.val w)
          (∑' l : L.lattice, traceNegativeZetaTerm l.val w) := (trace_negative_zeta_sum L).hasSum
      exact (e.hasSum_iff (f := fun l : L.lattice => -traceNegativeZetaTerm l.val w)).mpr h.neg
    unfold dlmfZeta
    symm
    rw [← sub_eq_iff_eq_add']
    symm
    apply HasSum.tsum_eq
    refine (hs.sub (hasSum_ite_eq (0 : ℤ × ℤ) (1 / w))).congr_fun ?_
    intro k
    symm
    change -traceNegativeZetaTerm (Λ k) w - _ = _
    by_cases hk : k = 0
    · simp [hk,traceNegativeZetaTerm,one_div]
    · simp [hk,period,traceNegativeZetaTerm,one_div] <;> ring
  refine ⟨-L.weierstrassP z,by rw [eqζ]; exact trace_period_zeta_deriv L z avoid,?_⟩
  rw [neg_neg]
  change dlmfWp a b z = (⟨2*a,2*b,hi⟩ : PeriodPair).weierstrassP z
  rw [vectorArchWp,dlmfWp,FW.wp]
  simp only [period]
  <;> rfl

#print axioms chainSelectDlmf
end Q484.JointCrystal
