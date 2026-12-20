import Q484.Crystal.Lift

namespace Q484.CrystalFull

/- The differential in a fixed tangent basis is a ring map.
   The two identities below are identities of endomorphisms. -/
theorem deuring72_cartier_shift {R k : Type*} [Ring R] [Field k]
    (D : R →+* k) (α dual : R) (t n : ℤ)
    (trace : α + dual = (t : R)) (norm : α * dual = (n : R))
    (even : ∀ m : ℤ, ((m^2 + t*m + n : ℤ) : k) = 0) :
    (2 : k) = 0 ∧ ∃ m : ℤ, (m = 0 ∨ m = 1) ∧
      D (α + (m : R)) = 0 ∧ D (dual + (m : R)) = 1 := by
  have ht : D α + D dual = (t : k) := by rw [← map_add, trace, map_intCast]
  have hn : D α * D dual = (n : k) := by rw [← map_mul, norm, map_intCast]
  obtain ⟨m, hm⟩ := Q484.Crystal.lift_tangent_choice _ _ _ _ ht hn
  rcases hm with h | ⟨h2, h01, ha, hb⟩
  · have he := even m
    push_cast at he
    exact (h he).elim
  · exact ⟨h2, m, h01, by rw [map_add, map_intCast, ha],
      by rw [map_add, map_intCast, hb]⟩

/- A nontrivial geometric 2-torsion point in the ambient curve. -/
theorem deuring72_ordinary_point {G E : Type*} [Group G] [Group E] [Finite G]
    (ι : G →* E) (hinj : Function.Injective ι) (even : 2 ∣ Nat.card G) :
    ∃ P : E, P ≠ 1 ∧ P ^ 2 = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 even
  refine ⟨ι g, ?_, ?_⟩
  · intro h
    have he := hinj (h.trans (map_one ι).symm)
    rw [he, orderOf_one] at hg
    contradiction
  · rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]

/- Geometric points of the Cartier dual of a constant 2-group are
   multiplicative characters. The proof needs only the exponent bound. -/
theorem deuring72_character {k G : Type*} [Field k] [Group G]
    (h2 : (2 : k) = 0) (a : ℕ) (exponent : ∀ x : G, x ^ (2 ^ a : ℕ) = 1)
    (χ : G →* kˣ) : χ = 1 := by
  have kill : ∀ b : ℕ, ∀ z : k, z ^ (2 ^ b : ℕ) = 1 → z = 1 := by
    intro b
    induction b with
    | zero => intro z h; simpa using h
    | succ b ih =>
      intro z h
      rw [pow_succ, mul_comm (2 ^ b : ℕ), pow_mul] at h
      have hz := ih (z ^ 2) h
      have hsq : (z - 1)^2 = 0 := by
        rw [sub_sq, h2, hz]
        linear_combination h2
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  ext x
  have h := congrArg (fun u : kˣ => (u : k)) (congrArg χ (exponent x))
  simp at h
  exact kill a _ h

theorem deuring72_curve_point {k : Type*} [Field k] [DecidableEq k]
    (Y : WeierstrassCurve k) [Y.IsElliptic]
    (δ : AddMonoid.End Y.toAffine.Point) [Finite δ.ker]
    (even : 2 ∣ Nat.card δ.ker) :
    ∃ P : Y.toAffine.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 ∧ δ P = 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' 2 even
  refine ⟨g.val, ?_, ?_, g.property⟩
  · intro eq
    have he : g = 0 := Subtype.ext eq
    rw [he, addOrderOf_zero] at hg
    contradiction
  · have hp : (2 : ℕ) • g = 0 := by rw [← hg, addOrderOf_nsmul_eq_zero]
    exact congrArg (fun x : δ.ker => x.val) hp

end Q484.CrystalFull

