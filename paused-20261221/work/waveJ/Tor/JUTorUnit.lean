import JLTorAction

open scoped Classical

namespace Q484.Local

/-- A unit power permutes an entire torsion grid. The inverse is given
by an explicit congruence witness, including for the trivial grid. -/
theorem fw_torsion_unit_sublevel {G : Type*} [CommGroup G]
    (T : Finset G) {N a b q : ℕ} (hab : a * b = 1 + N * q)
    (hT : ∀ x, x ∈ T ↔ x ^ N = 1) (f : G → ℝ) (r : ℝ) :
    (T.filter (fun x => f (x ^ a) ≤ r)).card =
      (T.filter (fun x => f x ≤ r)).card := by
  have stable (x : G) (hx : x ∈ T) (m : ℕ) : x ^ m ∈ T := by
    apply (hT _).mpr
    rw [← pow_mul, Nat.mul_comm m N, pow_mul, (hT x).mp hx, one_pow]
  have cancel (x : G) (hx : x ∈ T) : (x ^ a) ^ b = x := by
    rw [← pow_mul, hab, pow_add, pow_one, pow_mul, (hT x).mp hx, one_pow, mul_one]
  refine Finset.card_bij (fun x _ => x ^ a) ?_ ?_ ?_
  · intro x hx
    obtain ⟨ht, hf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨stable x ht a, hf⟩
  · intro x hx y hy he
    exact (cancel x (Finset.mem_filter.mp hx).1).symm.trans
      ((congrArg (fun z : G => z ^ b) he).trans (cancel y (Finset.mem_filter.mp hy).1))
  · intro y hy
    obtain ⟨ht, hf⟩ := Finset.mem_filter.mp hy
    have e : (y ^ b) ^ a = y := by
      rw [← pow_mul, Nat.mul_comm b a, pow_mul, cancel y ht]
    exact ⟨y ^ b, Finset.mem_filter.mpr ⟨stable y ht b, by rw [e]; exact hf⟩, e⟩

end Q484.Local
