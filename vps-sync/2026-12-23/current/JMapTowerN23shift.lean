import Q484.CrystalFull.Deuring72Trace
import Q484.CrystalFull.Deuring72Cartier

namespace Q484.CrystalFull
open Q484.Crystal

theorem n23shift {R k : Type*} [Ring R] [CharZero R] [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (α : R) (ns : ∀ z : ℤ, α ≠ (z : R)) (t : ℤ)
    (traceEq : α + dual α = (t : R)) (D : R →+* k) :
    ∃ m : ℤ, ∃ β : R, β = α + (m : R) ∧ β - (m : R) = α ∧
      0 < deg β ∧ deg β = m^2 + t*m + deg α ∧ D (dual β) ≠ 0 ∧
      (¬ p ∣ (deg β).toNat ∨
        (p = 2 ∧ (∀ z : ℤ, (deg (α + (z : R)) : k) = 0) ∧
         (deg α : k) = 0 ∧ (t : k) = 1 ∧ (m = 0 ∨ m = 1) ∧
         D β = 0 ∧ D (dual β) = 1 ∧
         ∃ a d : ℕ, 0 < a ∧ Odd d ∧ (deg β).toNat = 2^a*d)) := by
  have formula (m : ℤ) : deg (α + (m : R)) = m^2 + t*m + deg α := by
    have h := deuring72_degree dual fixInt deg norm α t traceEq 1 m
    simpa only [Int.cast_one, one_mul, one_pow, mul_comm m t, add_comm, add_left_comm,
      add_assoc] using h
  have positive (m : ℤ) : 0 < deg (α + (m : R)) := by
    apply pos
    intro h
    apply ns (-m)
    rw [Int.cast_neg]
    exact eq_neg_of_add_eq_zero_left h
  have cast (m : ℤ) : ((deg (α + (m : R))).toNat : k) = (deg (α + (m : R)) : k) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (positive m).le]
  by_cases all : ∀ z : ℤ, (deg (α + (z : R)) : k) = 0
  · have even (m : ℤ) : ((m^2 + t*m + deg α : ℤ) : k) = 0 := by rw [← formula]; exact all m
    obtain ⟨h2,hd,ht⟩ := lift_degree_exception (t : k) (deg α : k)
      (fun m => by simpa using even m)
    have hp : p = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2))
    obtain ⟨_,m,hm,hα,hδ⟩ := deuring72_cartier_shift D α (dual α) t (deg α) traceEq (norm α) even
    rw [← fixInt m, ← map_add dual] at hδ
    refine ⟨m,α + (m : R),rfl,add_sub_cancel_right _ _,positive m,formula m,
      by rw [hδ]; exact one_ne_zero,Or.inr ⟨hp,all,hd,ht,hm,hα,hδ,?_⟩⟩
    have div : 2 ∣ (deg (α + (m : R))).toNat := by
      rw [← hp, ← CharP.cast_eq_zero_iff k p, cast]
      exact all m
    obtain ⟨a,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd
      (show (deg (α + (m : R))).toNat ≠ 0 by have hpos := positive m; omega)
    refine ⟨a,d,?_,odd,eq⟩
    by_contra! ha
    rw [eq,Nat.eq_zero_of_le_zero ha,pow_zero,one_mul] at div
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr div)
  · obtain ⟨m,hm⟩ := not_forall.mp all
    refine ⟨m,α + (m : R),rfl,add_sub_cancel_right _ _,positive m,formula m,?_,Or.inl ?_⟩
    · intro h
      apply hm
      rw [← map_intCast D, ← norm, map_mul, h, mul_zero]
    · rw [← CharP.cast_eq_zero_iff k p, cast]
      exact hm

#print axioms n23shift
end Q484.CrystalFull
