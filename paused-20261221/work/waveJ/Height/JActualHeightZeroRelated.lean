import Q484.Crystal.TraceTransportRelated
namespace Q484.Crystal
open IsLocalRing
set_option maxHeartbeats 4000000
variable {S : Type} [CommRing S] [IsLocalRing S] {p : ℕ} [Fact p.Prime]

theorem actualFixedResidue (hv : ¬ IsUnit (p:S)) (x y : S)
    (hx : x - x ^ p ∈ Ideal.span {(p:S)})
    (hy : y - y ^ p ∈ Ideal.span {(p:S)})
    (same : residue S x = residue S y) :
    x - y ∈ Ideal.span {(p:S)} := by
  have factor (n : ℕ) : ∃ t : S,
      x^(n+1) - y^(n+1) = (x-y)*t ∧
        residue S t = ((n+1:ℕ) : ResidueField S) * (residue S y)^n := by
    induction n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨t,ht,hr⟩ := ih
      refine ⟨x*t + y^(n+1), ?_, ?_⟩
      · calc
          _ = x * (x^(n+1) - y^(n+1)) + (x-y)*y^(n+1) := by
            rw [pow_succ x (n+1), pow_succ y (n+1)]
            ring
          _ = _ := by rw [ht]; ring
      · rw [map_add, map_mul, map_pow, hr, same]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, pow_succ]
        ring
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  obtain ⟨t,ht,hr⟩ := factor n
  change p = n + 1 at hn
  rw [← hn] at ht hr
  have hp : residue S (p:S) = 0 := by
    by_contra h
    exact hv ((residue_ne_zero_iff_isUnit _).mp h)
  rw [map_natCast] at hp
  have unit : IsUnit (1-t) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, map_one, hr, hp, zero_mul, sub_zero]
    exact one_ne_zero
  have e : (x-y)*(1-t) ∈ Ideal.span {(p:S)} := by
    rw [mul_sub, mul_one, ← ht, show x-y-(x^p-y^p) = (x-x^p)-(y-y^p) by ring]
    exact sub_mem hx hy
  obtain ⟨u,hu⟩ := unit
  rw [← hu] at e
  have r := Ideal.mul_mem_right u.inv (Ideal.span {(p:S)}) e
  rw [mul_assoc, u.val_inv, mul_one] at r
  exact r

theorem actualZeroRelated (hv : ¬ IsUnit (p:S))
    {H Z : WeierstrassCurve.Affine S}
    (h : TraceFrobRelated p 1 H H) (z : TraceFrobRelated p 1 Z Z)
    (same : Z.map (residue S) = H.map (residue S)) :
    TraceFrobRelated p 0 H Z := by
  rw [WeierstrassCurve.ext_iff] at same
  simp only [TraceFrobRelated, pow_one, pow_zero] at h z ⊢
  exact ⟨actualFixedResidue hv _ _ z.1 h.1 same.1,
    actualFixedResidue hv _ _ z.2.1 h.2.1 same.2.1,
    actualFixedResidue hv _ _ z.2.2.1 h.2.2.1 same.2.2.1,
    actualFixedResidue hv _ _ z.2.2.2.1 h.2.2.2.1 same.2.2.2.1,
    actualFixedResidue hv _ _ z.2.2.2.2 h.2.2.2.2 same.2.2.2.2⟩
end Q484.Crystal
