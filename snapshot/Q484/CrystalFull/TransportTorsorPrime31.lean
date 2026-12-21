import Q484.CrystalFull.TransportFrobReference

namespace Q484.Crystal
variable {p : ℕ} [Fact p.Prime]

theorem torsorPrimeRelated31 (A : WeierstrassCurve.Affine ℤ_[p]) :
    TraceFrobRelated p 1 A A := by
  have step (x : ℤ_[p]) : x - x ^ (p ^ 1) ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  exact ⟨step _, step _, step _, step _, step _⟩

theorem torsorPrimePowers31 {R : Type*} [CommRing R] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (hv : ¬ IsUnit (p : R))
    (A : WeierstrassCurve.Affine ℤ_[p]) (f : ℤ_[p] →+* R)
    [(A.map f).IsElliptic] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (b : TraceFrobRelated p 0 (A.map f) W) (c : TraceFrobRelated p 0 W (A.map f))
    (n : ℕ) (w : TraceFrobRelated p n W W) :
    c.matrix hv * w.matrix hv * b.matrix hv =
      (((torsorPrimeRelated31 A).map f).matrix hv) ^ n :=
  transport_frob_reference_powers hv ((torsorPrimeRelated31 A).map f) b c n w

#print axioms torsorPrimeRelated31
#print axioms torsorPrimePowers31
end Q484.Crystal
