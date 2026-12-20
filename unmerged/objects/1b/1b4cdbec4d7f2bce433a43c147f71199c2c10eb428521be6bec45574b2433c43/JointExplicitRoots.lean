import Q484.Rank.JointExplicitRank
import Q484.Mixed.Divisible

namespace Q484.Rank

/-- One may take any system of roots for the fractions m/n, even without
compatibility. Changing roots only changes the root-of-unity factor. -/
theorem muInfinityPowers_eq_roots {G : Type*} [CommGroup G] (u : G)
    (root : {n : ℕ // 0 < n} → G) (hroot : ∀ n, root n ^ n.val = u) (x : G) :
    x ∈ muInfinityPowers u ↔
      ∃ (ζ : G) (r : ℕ) (_ : 0 < r), ζ ^ r = 1 ∧
        ∃ (n : {n : ℕ // 0 < n}) (m : ℤ), x = ζ * root n ^ m := by
  rw [mem_muInfinityPowers]
  constructor
  · rintro ⟨n,m,hn,h⟩
    let k : {n : ℕ // 0 < n} := ⟨n,hn⟩
    refine ⟨x / root k ^ m,n,hn,?_,k,m,(div_mul_cancel _ _).symm⟩
    have hr : root k ^ n = u := hroot k
    rw [div_pow, ← zpow_natCast (root k ^ m), ← zpow_mul, mul_comm m,
      zpow_mul, zpow_natCast, hr, h, div_eq_mul_inv, mul_inv_cancel]
  · rintro ⟨ζ,r,hr,hζ,n,m,rfl⟩
    refine ⟨r*n.val, m*r, Nat.mul_pos hr n.property, ?_⟩
    rw [mul_pow, pow_mul, hζ, one_pow, one_mul, Nat.mul_comm r n.val, pow_mul,
      ← zpow_natCast (root n ^ m), ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
      hroot, zpow_mul, zpow_natCast]

theorem muInfinityPowers_roots_exist {K : Type} [Field K] [IsAlgClosed K] (u : Kˣ) :
    ∃ root : {n : ℕ // 0 < n} → Kˣ, ∀ n, root n ^ n.val = u := by
  choose root h using fun n : {n : ℕ // 0 < n} => Q484.Mixed.unit_pow_onto n.val n.property u
  exact ⟨root,h⟩

#print axioms muInfinityPowers_eq_roots
#print axioms muInfinityPowers_roots_exist
end Q484.Rank
