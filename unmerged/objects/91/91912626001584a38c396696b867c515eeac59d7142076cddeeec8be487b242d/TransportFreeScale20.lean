import Q484.CrystalFull.TransportFreeMul20

namespace Q484.CrystalFull.FreePDFlow
variable {U S : Type*} [CommRing U] [CommRing S] [Algebra U S] {I : Ideal U}

theorem γ_mul (F : FreePDFlow U S) (d : DividedPowers I) {x : S} (hx : F.ε x ∈ I)
    (n : ℕ) (a : S) : F.γ d n (a*x) = a^n * F.γ d n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : F.ε (a*x) ∈ I := by
      rw [map_mul]
      exact I.mul_mem_left _ hx
    apply F.ext_value
    · rw [F.γ_const d ha,map_mul,map_mul,map_pow,F.γ_const d hx,d.dpow_mul hx]
    · have hm := F.mul_γ d hx 1 n
      rw [F.γ_one d hx,Nat.add_comm 1 n,Nat.choose_one_right] at hm
      rw [F.γ_deriv d,ih,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz_pow,
        F.γ_deriv d,Nat.add_sub_cancel,← Nat.cast_smul_eq_nsmul S]
      simp only [smul_eq_mul]
      linear_combination (a^n * F.δ a) * hm

#print axioms γ_mul
end Q484.CrystalFull.FreePDFlow
