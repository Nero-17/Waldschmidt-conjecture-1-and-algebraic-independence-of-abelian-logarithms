import Q484.Crystal.ExceptionNeroFirstCMShiftCubeLocN7
import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7

namespace Q484.Crystal.NeroFirstCopy
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

set_option maxHeartbeats 4200000 in
theorem firstCMShiftCubeInfN7 (d : Derivation O A A) (ζ : O)
    (hζ : ζ^2+ζ+1 = 0) (t z : A)
    (ht : d t = -pdInfinityFz (firstCMCurve ζ) t z)
    (hz : d z = pdInfinityFx (firstCMCurve ζ) t z)
    (gen : ∀ a : A, ∃ b ∈ Algebra.adjoin O ({t,z} : Set A),
      IsUnit b ∧ a*b ∈ Algebra.adjoin O ({t,z} : Set A)) :
    ∀ a : A, Ideal.Quotient.mk (Ideal.span ({algebraMap O A (ζ-1)} : Set A))
      (d (d (d a))) = 0 := by
  let I := Ideal.span ({algebraMap O A (ζ-1)} : Set A)
  let q := Ideal.Quotient.mk I
  have step {a b : A} (e : q a = q b) : q (d a) = q (d b) := by
    have he : a-b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (show q (a-b) = 0 by rw [map_sub,e,sub_self])
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp he
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,hc,Derivation.leibniz,Derivation.map_algebraMap,
      smul_zero,add_zero,smul_eq_mul,map_mul]
    have hq : q (algebraMap O A (ζ-1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hq,zero_mul]
  have hq : q (algebraMap O A ζ) = 1 := by
    have e : q (algebraMap O A (ζ-1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_one,map_sub,map_one] at e
    exact sub_eq_zero.mp e
  have h3 : (3 : A ⧸ I) = 0 := by
    have e := congrArg (fun a => q (algebraMap O A a)) hζ
    simp only [map_add,map_pow,map_one,map_zero,hq] at e
    linear_combination e
  have qt : q (d t) = -1+q t*q z := by
    rw [ht]
    simp only [pdInfinityFz,firstCMCurve,map_sub,map_add,map_neg,map_mul,map_pow,
      map_zero,map_one,map_ofNat,hq]
    linear_combination (-q t*q z)*h3
  have qz : q (d z) = (q z)^2 := by
    rw [hz]
    simp only [pdInfinityFx,firstCMCurve,map_sub,map_add,map_neg,map_mul,map_pow,
      map_zero,map_one,map_ofNat,hq]
    linear_combination (-(q t)^2)*h3
  have h1 : d 1 = 0 := by simpa using d.map_algebraMap (1 : O)
  have tt : q (d (d t)) = q (-z + (t*z*z + t*z*z)) := by
    rw [step (a := d t) (b := -1+t*z) (by rw [qt,map_add,map_neg,map_one,map_mul])]
    simp only [map_add,map_neg,h1,map_zero,Derivation.leibniz,smul_eq_mul,map_mul,qt,qz]
    ring
  have zz : q (d (d z)) = q (z*z*z + z*z*z) := by
    rw [step (a := d z) (b := z*z) (by rw [qz,map_mul,pow_two])]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,qz]
    ring
  refine firstCMShiftCubeLocN7 d ζ hζ t z gen ?_ ?_
  · change q (d (d (d t))) = 0
    rw [step tt]
    simp only [map_add,map_neg,Derivation.leibniz,smul_eq_mul,map_mul,qt,qz]
    linear_combination (-(q z)^2+2*q t*(q z)^3)*h3
  · change q (d (d (d z))) = 0
    rw [step zz]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,qz]
    linear_combination (2*(q z)^4)*h3

#print axioms firstCMShiftCubeInfN7
end Q484.Crystal.NeroFirstCopy
