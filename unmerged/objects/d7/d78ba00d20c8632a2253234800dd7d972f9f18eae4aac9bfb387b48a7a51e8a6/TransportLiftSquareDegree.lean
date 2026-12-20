import Q484.CrystalFull.TransportLiftSquareFixed
namespace Q484.Crystal
theorem transport_finite_degree (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Finite k] [CharP k p] : ∃ d : ℕ, Nat.card k = p^d := by
  letI := Fintype.ofFinite k
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  refine ⟨Module.finrank (ZMod p) k,?_⟩
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]
#print axioms transport_finite_degree
theorem transport_fixed_finite {p : ℕ} [Fact p.Prime] {ι σ B : Type*} [Finite ι] [CommRing B]
    (O k : ι → Type*) [∀ i, CommRing (O i)] [∀ i, Field (k i)] [∀ i, Finite (k i)]
    [∀ i, CharP (k i) p]
    (π : ∀ i, O i →+* k i) (ker : ∀ i, RingHom.ker (π i) = Ideal.span {(p:O i)}) :
    ∃ r : ℕ, 1 < p^r ∧
      ∀ i (f : O i →+* B) (P : MvPolynomial σ (O i)) (j : σ →₀ ℕ),
      (MvPolynomial.map f P).coeff j ^ (p^r) - (MvPolynomial.map f P).coeff j ∈
        Ideal.span {(p:B)} := by
  choose d hd using fun i => transport_finite_degree p (k i)
  obtain ⟨r,h,_,hfix⟩ := transport_fixed_common (B:=B) (σ:=σ) O k π ker d hd
  exact ⟨r,h,hfix⟩
#print axioms transport_fixed_finite
end Q484.Crystal

