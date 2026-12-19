import Q484.CrystalFull.JetModelNonunit
import Q484.CrystalFull.TransportLiftSquareFrobEventually
namespace Q484.Crystal
open MvPolynomial Q484.CrystalFull
variable {O k B σ : Type*} [CommRing O] [Field k] [Finite k] [CommRing B]
    {p d r : ℕ}
theorem transport_fixed_polynomial (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O)}) (card : Nat.card k = p^d)
    (dvd : d ∣ r) (f : O →+* B) (P : MvPolynomial σ O) (j : σ →₀ ℕ) :
    (MvPolynomial.map f P).coeff j ^ (p^r) - (MvPolynomial.map f P).coeff j ∈
      Ideal.span {(p:B)} := by
  obtain ⟨n,rfl⟩ := dvd
  rw [coeff_map,← map_pow,← map_sub]
  have le : Ideal.span {(p:O)} ≤ (Ideal.span {(p:B)}).comap f := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change f (p:O) ∈ Ideal.span {(p:B)}
    rw [map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply le
  let q := Ideal.Quotient.mk (Ideal.span {(p:O)})
  have hx : q (P.coeff j) ^ (p^d) = q (P.coeff j) := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr ((jetModelResidue π ker card).2 _)
  apply Ideal.Quotient.eq.mp
  change q _ = q _
  rw [map_pow,pow_mul]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih,hx]

theorem transport_fixed_padic [Fact p.Prime] (r : ℕ) (f : ℤ_[p] →+* B)
    (P : MvPolynomial σ ℤ_[p]) (j : σ →₀ ℕ) :
    (MvPolynomial.map f P).coeff j ^ (p^r) - (MvPolynomial.map f P).coeff j ∈
      Ideal.span {(p:B)} := by
  apply transport_fixed_polynomial (d:=1) PadicInt.toZMod _ _ (one_dvd r)
  · rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p]
  · rw [Nat.card_eq_fintype_card,ZMod.card,pow_one]

theorem transport_fixed_common {ι : Type*} [Finite ι] [Fact p.Prime]
    (O k : ι → Type*) [∀ i, CommRing (O i)] [∀ i, Field (k i)] [∀ i, Finite (k i)]
    (π : ∀ i, O i →+* k i) (ker : ∀ i, RingHom.ker (π i) = Ideal.span {(p:O i)})
    (d : ι → ℕ) (card : ∀ i, Nat.card (k i) = p^(d i)) :
    ∃ r : ℕ, 1 < p^r ∧ (∀ i, d i ∣ r) ∧
      ∀ i (f : O i →+* B) (P : MvPolynomial σ (O i)) (j : σ →₀ ℕ),
      (MvPolynomial.map f P).coeff j ^ (p^r) - (MvPolynomial.map f P).coeff j ∈
        Ideal.span {(p:B)} := by
  classical
  letI := Fintype.ofFinite ι
  have pos (i : ι) : 0 < d i := by
    have h := (jetModelResidue (π i) (ker i) (card i)).1
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at h
    exact (lt_irrefl _ h)
  have dv (i : ι) : d i ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  refine ⟨∏ j, d j,one_lt_pow₀ (Fact.out : p.Prime).one_lt
    (Finset.prod_pos (fun i _ => pos i)).ne',dv,?_⟩
  intro i
  exact transport_fixed_polynomial (π i) (ker i) (card i) (dv i)
#print axioms transport_fixed_padic
#print axioms transport_fixed_common
end Q484.Crystal
