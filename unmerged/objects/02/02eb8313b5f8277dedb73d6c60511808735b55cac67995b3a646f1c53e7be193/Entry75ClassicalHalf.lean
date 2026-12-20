import Q484.HeightComplex.MarkedArchLegendre
import Q484.Crystal.TracePeriodPrimitive
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightFull.MarkedArchClassical
set_option maxHeartbeats 1200000

theorem entry75ClassicalHalf (leg : classicalLegendreRelation)
    (Λ : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ)
    (L : PeriodPair) (periods : Set.range Λ = (L.lattice : Set ℂ))
    (orient : 0 < (Λ (1,0) / Λ (0,1)).im) :
    tracePeriodZeta L (Λ (0,1) / 2) * (Λ (1,0) / 2) -
      tracePeriodZeta L (Λ (1,0) / 2) * (Λ (0,1) / 2) =
        Real.pi * Complex.I / 2 := by
  have nz : Λ (0,1) ≠ 0 := by
    intro h
    simp [h] at orient
  let P : FW.Periods := ⟨Λ (1,0),Λ (0,1),by
    intro x y h
    have hh := congrArg (fun u => u / Λ (0,1)) h
    simp only [add_div, mul_div_assoc, div_self nz, mul_one, zero_div] at hh
    have hi := congrArg Complex.im hh
    simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.zero_im] at hi
    have hx := (mul_eq_zero.mp hi).resolve_right orient.ne'
    exact ⟨hx,by simpa [hx,nz] using h⟩⟩
  let e : (ℤ × ℤ) ≃ L.lattice := Equiv.ofBijective
    (fun k => ⟨Λ k, by change Λ k ∈ (L.lattice : Set ℂ); rw [← periods]; exact ⟨k,rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),by
      intro w
      obtain ⟨k,hk⟩ := show w.val ∈ Set.range Λ by rw [periods]; exact w.property
      exact ⟨k,Subtype.ext hk⟩⟩
  have period (k : ℤ × ℤ) : FW.period P k = Λ k := by
    have he : k.1 • ((1,0) : ℤ × ℤ) + k.2 • ((0,1) : ℤ × ℤ) = k := by ext <;> simp
    have hm := congrArg Λ he
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at hm
    exact hm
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
  simpa only [hz] using leg P orient
#print axioms entry75ClassicalHalf
end Q484.JointCrystal



