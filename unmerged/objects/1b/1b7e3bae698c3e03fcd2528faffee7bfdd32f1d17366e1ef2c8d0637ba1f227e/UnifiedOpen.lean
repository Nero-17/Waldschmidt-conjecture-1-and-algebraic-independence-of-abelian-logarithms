import Q484.Signed.SelmerContinuousInputs
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.RingTheory.PowerSeries.Ideal
namespace Q484.Signed
open PowerSeries IsLocalRing
open scoped PowerSeries.WithPiTopology
set_option maxHeartbeats 1800000
theorem unified_open {p : ℕ} [Fact p.Prime] (I : Ideal (PowerSeries ℤ_[p]))
    (m n : ℕ) (hp : (p : PowerSeries ℤ_[p]) ^ m ∈ I)
    (hg : (X + 1 : PowerSeries ℤ_[p]) ^ (p ^ n) - 1 ∈ I) :
    IsOpen (X := PowerSeries ℤ_[p]) I := by
  have le : maximalIdeal (PowerSeries ℤ_[p]) ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro J ⟨ij,hj⟩
    letI := hj
    have pj : (p : PowerSeries ℤ_[p]) ∈ J := hj.mem_of_pow_mem m (ij hp)
    letI : CharP (PowerSeries ℤ_[p] ⧸ J) p :=
      (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime p)).2 (by
        simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr pj))
    have xj : (X : PowerSeries ℤ_[p]) ∈ J := by
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr (ij hg)
      rw [map_sub,map_pow,map_add,map_one,add_pow_char_pow,one_pow,add_sub_cancel_right] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero h)
    intro r hr
    have h : constantCoeff r ∈ maximalIdeal ℤ_[p] := by
      rw [mem_maximalIdeal,mem_nonunits_iff]
      exact fun hu => hr (isUnit_iff_constantCoeff.mpr hu)
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
    obtain ⟨z,hz⟩ := h
    have hc : C (constantCoeff r) ∈ J := by
      rw [hz,map_mul,map_natCast]
      exact J.mul_mem_right _ pj
    obtain ⟨v,hv⟩ := X_dvd_iff.mpr (show constantCoeff (r - C (constantCoeff r)) = 0 by simp)
    exact (J.sub_mem_iff_left hc).mp (hv.symm ▸ J.mul_mem_right v xj)
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le (IsNoetherian.noetherian _)
  exact AddSubgroup.isOpen_mono (H₁ := (maximalIdeal (PowerSeries ℤ_[p]) ^ k).toAddSubgroup)
    (H₂ := I.toAddSubgroup) hk (IsLocalRing.isOpen_maximalIdeal_pow _ _)
#print axioms unified_open
end Q484.Signed

