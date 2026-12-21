import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal

variable {A B I : Type*} [AddCommGroup A] [AddCommGroup B]

theorem cm_tower_finite_translation (embed : A →+ B)
    (algebraic : Nat.Primes → ℕ → I → A)
    (analytic : Nat.Primes → ℕ → I → B)
    (base : ∀ (p : Nat.Primes) i,
      embed (p.val • algebraic p 0 i) = p.val • analytic p 0 i)
    (algStep : ∀ (p : Nat.Primes) k i, p.val • algebraic p (k+1) i = algebraic p k i)
    (anStep : ∀ (p : Nat.Primes) k i, p.val • analytic p (k+1) i = analytic p k i)
    (p : Nat.Primes) (N : ℕ) :
    (∀ i, p.val ^ (N+1) • (embed (algebraic p N i) - analytic p N i) = 0) ∧
    ∃ t : I → B, (∀ i, p.val ^ (N+1) • t i = 0) ∧
      ∀ k ≤ N, ∀ i, embed (algebraic p k i) = analytic p k i + p.val ^ (N-k) • t i := by
  let difference (k : ℕ) (i : I) := embed (algebraic p k i) - analytic p k i
  have step (k : ℕ) (i : I) : p.val • difference (k+1) i = difference k i := by
    unfold difference
    rw [smul_sub, ← map_nsmul, algStep, anStep]
  have lower (k d : ℕ) (i : I) : p.val ^ d • difference (k+d) i = difference k i := by
    induction d with
    | zero => simp
    | succ d ih =>
      change p.val ^ (d+1) • difference ((k+d)+1) i = difference k i
      rw [pow_succ, mul_smul, step, ih]
  have tors (i : I) : p.val ^ (N+1) • difference N i = 0 := by
    have h := lower 0 N i
    rw [Nat.zero_add] at h
    rw [pow_succ', mul_smul, h]
    unfold difference
    rw [smul_sub, ← map_nsmul, base, sub_self]
  refine ⟨tors, difference N, tors, ?_⟩
  intro k hk i
  have h := lower k (N-k) i
  rw [Nat.add_sub_of_le hk] at h
  rw [h]
  unfold difference
  rw [add_comm, sub_add_cancel]

end Q484.JointCrystal
