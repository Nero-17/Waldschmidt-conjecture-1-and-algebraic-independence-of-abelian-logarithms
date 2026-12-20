import Q484.CrystalFull.TransportFreeMul20

namespace Q484.CrystalFull.FreePDFlow
variable {U S : Type*} [CommRing U] [CommRing S] [Algebra U S] {I : Ideal U}

theorem γ_comp (F : FreePDFlow U S) (d : DividedPowers I) {x : S} (hx : F.ε x ∈ I)
    (m n : ℕ) (hn : n ≠ 0) :
    F.γ d m (F.γ d n x) = (Nat.uniformBell m n : S) * F.γ d (m*n) x := by
  cases n with
  | zero => contradiction
  | succ t =>
    induction m with
    | zero => rw [zero_mul,γ_zero,γ_zero,Nat.uniformBell_zero_left,Nat.cast_one,one_mul]
    | succ m ih =>
      apply F.ext_value
      · rw [F.γ_const d (F.γ_mem d hx hn), F.γ_const d hx, d.dpow_comp hn hx,
          map_mul, map_natCast, F.γ_const d hx]
      · rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.uniformBell_succ_left,
          Nat.succ_mul, show m*(t+1)+(t+1)-1 = m*(t+1)+t by omega,
          Nat.add_sub_cancel, show m*(t+1)+(t+1) = (m*(t+1)+t)+1 by omega,
          F.γ_deriv d m, F.γ_deriv d t, F.γ_deriv d (m*(t+1)+t), ih,
          Nat.cast_mul]
        rw [mul_assoc, ← mul_assoc (F.γ d (m*(t+1)) x), mul_comm (F.γ d (m*(t+1)) x),
          F.mul_γ d hx t (m*(t+1)), add_comm t (m*(t+1))]
        ring
#print axioms γ_comp
end Q484.CrystalFull.FreePDFlow
