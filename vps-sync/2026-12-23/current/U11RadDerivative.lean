import Mathlib

namespace Q484.Mixed
open Polynomial IsDiscreteValuationRing IsLocalRing Module
open scoped Classical

noncomputable def u11DvrOrd {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (a : A) : ℕ := (addVal A a).toNat

/- The exponent is measured by the length of the actual different quotient.
The filtered terms below use the derivative exponent, not the original exponent. -/
set_option maxHeartbeats 1600000 in
theorem u11RadDerivative
    (R K S L : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [CharZero R] [CharZero S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra R S] [Module.IsTorsionFree R S]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    (x : S) (hx : Irreducible x) (hgen : Algebra.adjoin R {x} = ⊤)
    (hfield : Algebra.adjoin K {algebraMap S L x} = ⊤)
    (he : 0 < (minpoly R x).natDegree)
    (hscale : ∀ a : R, a ≠ 0 → u11DvrOrd (algebraMap R S a) =
      (minpoly R x).natDegree * u11DvrOrd a) :
    let f := minpoly R x
    let e := f.natDegree
    let a := fun i : ℕ => ((i+1 : ℕ) : R) * f.coeff (i+1)
    let term := fun i : ℕ => algebraMap R S (a i) * x^i
    let support := (Finset.range e).filter fun i => term i ≠ 0
    let y := aeval x (derivative f)
    let d := (Module.length S (S ⧸ differentIdeal R S)).toNat
    y ≠ 0 ∧ differentIdeal R S = IsLocalRing.maximalIdeal S ^ d ∧
    d = u11DvrOrd y ∧ y = (∑ i ∈ support, term i) ∧
    (∀ i ∈ support, i < e) ∧ e-1 ∈ support ∧
    (∀ i ∈ support, term i ≠ 0) ∧
    (∀ i ∈ support, u11DvrOrd (term i) = i + e * u11DvrOrd (a i)) ∧
    u11DvrOrd (a (e-1)) = u11DvrOrd (e : R) ∧
    d = u11DvrOrd (∑ i ∈ support, term i) := by
  intro f e a term support y d
  have hi : IsIntegral R x := IsIntegralClosure.isIntegral R L x
  have hd : differentIdeal R S = Ideal.span {y} := by
    have h := conductor_mul_differentIdeal R K L x hfield
    rw [conductor_eq_top_of_adjoin_eq_top hgen, Ideal.top_mul] at h
    exact h
  have hy : y ≠ 0 := by
    have hn : aeval (algebraMap S L x) (derivative (minpoly K (algebraMap S L x))) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable K _).aeval_derivative_ne_zero (minpoly.aeval K _)
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hi, derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply] at hn
    intro hz
    exact hn ((congrArg (algebraMap S L) hz).trans (map_zero _))
  obtain ⟨n,hn⟩ := associated_pow_irreducible hy hx
  have hp : differentIdeal R S = IsLocalRing.maximalIdeal S ^ n := by
    rw [hd, hx.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr hn
  have hdval : d = n := by
    unfold d
    rw [hp, length_quotient_pow_maximalIdeal, ENat.toNat_natCast]
  have heq : d = u11DvrOrd y := by
    unfold u11DvrOrd
    rw [(addVal_eq_iff_associated _ _).mpr hn, hx.addVal_pow, ENat.toNat_natCast]
    exact hdval
  have hepos : 0 < e := he
  have hsum : y = ∑ i ∈ support, term i := by
    have hlt : (derivative f).natDegree < e :=
      (natDegree_derivative_le f).trans_lt (Nat.sub_lt hepos Nat.one_pos)
    unfold y support
    rw [Finset.sum_filter_ne_zero, (derivative f).as_sum_range_C_mul_X_pow' hlt, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold term a
    rw [map_mul, aeval_C, aeval_X_pow, coeff_derivative, Nat.cast_add, Nat.cast_one,
      mul_comm (f.coeff (i+1))]
  have hlead : a (e-1) = (e : R) := by
    unfold a
    rw [Nat.sub_add_cancel hepos, show f.coeff e = 1 from (minpoly.monic hi).coeff_natDegree,
      mul_one]
  refine ⟨hy, by rw [hdval]; exact hp, heq, hsum, ?_, ?_, ?_, ?_, congrArg u11DvrOrd hlead,
    heq.trans (congrArg u11DvrOrd hsum)⟩
  · intro i hi'
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi').1
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt hepos Nat.one_pos), ?_⟩
    unfold term
    rw [hlead, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hepos.ne') (pow_ne_zero _ hx.ne_zero)
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · intro i hi'
    have ht : term i ≠ 0 := (Finset.mem_filter.mp hi').2
    have hm : algebraMap R S (a i) ≠ 0 := left_ne_zero_of_mul ht
    have ha : a i ≠ 0 := by
      intro h
      apply hm
      rw [h, map_zero]
    calc
      u11DvrOrd (term i) = u11DvrOrd (algebraMap R S (a i)) + i := by
        unfold term u11DvrOrd
        rw [addVal_mul, hx.addVal_pow, ENat.toNat_add (n := (i : ENat))
          (mt addVal_eq_top_iff.mp hm) (by simp), ENat.toNat_natCast]
      _ = i + e * u11DvrOrd (a i) := by
        exact (congrArg (fun z : ℕ => z + i) (hscale _ ha)).trans (Nat.add_comm _ _)

#print axioms u11RadDerivative
end Q484.Mixed
