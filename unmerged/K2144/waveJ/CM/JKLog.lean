import JCMExpLift
import JKLabels

namespace Q484.JointCrystal

theorem cm_algebraic_exp_tower_of_labels {K V E G I : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [AddCommGroup G]
    (j : E →+ G) (inj : Function.Injective j)
    (div : ∀ p : Nat.Primes, Function.Surjective (fun x : E => p.val • x))
    (T : Nat.Primes → Type*) [∀ p, Finite (T p)]
    (left : ∀ p : Nat.Primes, {x : E // p.val • x = 0} ≃ T p)
    (right : ∀ p : Nat.Primes, {y : G // p.val • y = 0} ≃ T p)
    (exp : V →+ G) (mark : I → V) (P : I → E)
    (hmark : ∀ i, exp (mark i) = j (P i)) :
    ∃ tower : Nat.Primes → ℕ → I → E,
      (∀ p i, p.val • tower p 0 i = P i) ∧
      (∀ p k i, p.val • tower p (k+1) i = tower p k i) ∧
      ∀ p k i, j (tower p k i) = exp (((p.val : K) ^ (k+1))⁻¹ • mark i) := by
  exact cm_algebraic_exp_tower (K := K) j inj div
    (fun p => cm_torsion_of_labels j inj p.val (left p) (right p)) exp mark P hmark

end Q484.JointCrystal
