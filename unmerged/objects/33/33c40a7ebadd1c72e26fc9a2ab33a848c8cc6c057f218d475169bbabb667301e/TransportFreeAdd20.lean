import Q484.CrystalFull.TransportFreeFlow20
namespace Q484.CrystalFull.FreePDFlow
open Finset
variable {U S : Type*} [CommRing U] [CommRing S] [Algebra U S] {I : Ideal U}

theorem γ_add (F : FreePDFlow U S) (d : DividedPowers I) {x y : S}
    (hx : F.ε x ∈ I) (hy : F.ε y ∈ I) (n : ℕ) :
    F.γ d n (x+y) = (Finset.HasAntidiagonal.antidiagonal n).sum fun k => F.γ d k.1 x * F.γ d k.2 y := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => F.γ d i x * F.γ d j y)]
  induction n with
  | zero => simp
  | succ n ih =>
    apply F.ext_value
    · have hxy : F.ε (x+y) ∈ I := by rw [map_add]; exact I.add_mem hx hy
      rw [F.γ_const d hxy,map_add,d.dpow_add' hx hy,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,F.γ_const d hx,F.γ_const d hy]
    · rw [F.γ_deriv d n,ih,map_add,map_sum]
      simp only [Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
      rw [mul_add,add_comm,Finset.sum_mul,Finset.sum_mul]
      congr 1
      · conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.sub_self,γ_zero,Derivation.map_one_eq_zero,mul_zero,add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        have h : n + 1 - i = n - i + 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [h,F.γ_deriv]
        ring
      · conv_rhs => rw [Finset.sum_range_succ']
        simp only [γ_zero,Derivation.map_one_eq_zero,mul_zero,add_zero]
        apply Finset.sum_congr rfl
        intro i _
        rw [Nat.succ_sub_succ_eq_sub,F.γ_deriv]
        ring

#print axioms γ_add
end Q484.CrystalFull.FreePDFlow
