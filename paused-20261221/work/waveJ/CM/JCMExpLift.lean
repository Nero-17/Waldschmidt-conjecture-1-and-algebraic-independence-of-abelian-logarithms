import JCMLog
import JCMDescent

namespace Q484.JointCrystal

theorem cm_algebraic_exp_tower {K V E G I : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [AddCommGroup G]
    (j : E →+ G) (inj : Function.Injective j)
    (div : ∀ p : Nat.Primes, Function.Surjective (fun x : E => p.val • x))
    (tors : ∀ p : Nat.Primes, ∀ t : G, p.val • t = 0 → ∃ s : E, j s = t)
    (exp : V →+ G) (mark : I → V) (P : I → E)
    (hmark : ∀ i, exp (mark i) = j (P i)) :
    ∃ tower : Nat.Primes → ℕ → I → E,
      (∀ p i, p.val • tower p 0 i = P i) ∧
      (∀ p k i, p.val • tower p (k+1) i = tower p k i) ∧
      ∀ p k i, j (tower p k i) = exp (((p.val : K) ^ (k+1))⁻¹ • mark i) := by
  obtain ⟨analytic, start, step, formula⟩ :=
    cm_exp_division_tower (F := K) exp mark (fun i => j (P i)) hmark
  obtain ⟨tower, first, nextLevel, image⟩ :=
    cm_descend_analytic_tower j inj div tors P analytic start step
  exact ⟨tower, first, nextLevel, fun p k i => (image p k i).trans (formula p k i)⟩

end Q484.JointCrystal
