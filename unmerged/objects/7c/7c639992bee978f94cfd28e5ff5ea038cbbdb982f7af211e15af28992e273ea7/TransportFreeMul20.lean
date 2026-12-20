import Q484.CrystalFull.TransportFreeFlow20
namespace Q484.CrystalFull.FreePDFlow
variable {U S : Type*} [CommRing U] [CommRing S] [Algebra U S] {I : Ideal U}

theorem mul_γ (F : FreePDFlow U S) (d : DividedPowers I) {x : S}
    (hx : F.ε x ∈ I) (m n : ℕ) :
    F.γ d m x * F.γ d n x = ((m+n).choose m : S) * F.γ d (m+n) x := by
  induction m generalizing n with
  | zero => simp
  | succ m hm =>
    induction n with
    | zero => simp
    | succ n hn =>
      apply F.ext_value
      · rw [map_mul, map_mul, map_natCast, F.γ_const d hx, F.γ_const d hx,
          F.γ_const d hx, d.mul_dpow hx]
      · rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
          F.δ.leibniz, smul_eq_mul, smul_eq_mul, F.γ_deriv, F.γ_deriv,
          ← Nat.add_assoc (m+1) n 1, F.γ_deriv d (m+1+n), Nat.choose_succ_succ (m+1+n) m, Nat.cast_add]
        rw [show m+1+n = m+(n+1) by omega] at hn ⊢
        linear_combination (F.δ x) * hn + (F.δ x) * hm (n+1)

#print axioms mul_γ
end Q484.CrystalFull.FreePDFlow



