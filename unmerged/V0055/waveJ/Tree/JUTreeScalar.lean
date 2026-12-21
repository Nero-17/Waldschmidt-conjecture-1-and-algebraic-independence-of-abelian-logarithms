import Mathlib

namespace Q484.Curve

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (o : R →ₐ[k] k)

local notation "J" => Ideal.map φ.toRingHom (RingHom.ker o.toRingHom)

theorem juTreeScalar (r : R) :
    Ideal.Quotient.mkₐ k J (φ r) = algebraMap k (S ⧸ J) (o r) := by
  have hr : r - algebraMap k R (o r) ∈ RingHom.ker o.toRingHom := by
    change o (r - algebraMap k R (o r)) = 0
    rw [map_sub, o.commutes]
    simp
  have hm : φ (r - algebraMap k R (o r)) ∈ J :=
    Ideal.mem_map_of_mem φ.toRingHom hr
  have hz : Ideal.Quotient.mkₐ k J (φ (r - algebraMap k R (o r))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_sub, φ.commutes, map_sub, (Ideal.Quotient.mkₐ k J).commutes,
    sub_eq_zero] at hz
  exact hz

theorem juTreeScalar_mul (r : R) (s : S) :
    Ideal.Quotient.mkₐ k J (φ r * s) = o r • Ideal.Quotient.mkₐ k J s := by
  rw [map_mul, juTreeScalar φ o, Algebra.smul_def]

theorem juTreeScalar_sum {ι : Type*} (t : Finset ι) (r : ι → R) (s : ι → S) :
    Ideal.Quotient.mkₐ k J (∑ i ∈ t, φ (r i) * s i) =
      ∑ i ∈ t, o (r i) • Ideal.Quotient.mkₐ k J (s i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => juTreeScalar_mul φ o (r i) (s i)

end Q484.Curve
