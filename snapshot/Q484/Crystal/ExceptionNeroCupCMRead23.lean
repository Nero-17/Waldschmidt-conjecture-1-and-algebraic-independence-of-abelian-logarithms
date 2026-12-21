import Q484.Crystal.ExceptionNeroFirstCMLevelNatPD
namespace Q484.Crystal.NeroFirstCopy
open Module IsLocalRing

theorem cupCMRead23 {K H L : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3] (lift : L →+* K)
    {ι : Type} {Z : ι → Type} [∀ l, AddCommGroup (Z l)] [∀ l, Module K (Z l)]
    (f : ∀ l, Basis (Fin 2) K (Z l)) (y : ∀ l, H ≃ₗ[K] Z l)
    (e : (K × K) ≃ₗ[K] H) (cup : ∀ l, Z l →ₗ[K] Z l →ₗ[K] K)
    (alt : ∀ l z, cup l z z = 0) (target : ∀ l, cup l (f l 0) (f l 1) = 1)
    (m : ι → BV)
    (rows : ∀ l, cup l (y l (e (1,0))) (y l (e (0,1))) = lift (m l : L))
    (layers : ∀ l n, (-3 : firstCMLevelRing BV n) *
      algebraMap BV (firstCMLevelRing BV n) (m l) = -3) :
    ∀ l, (f l).repr (y l (e (1,0))) 0 * (f l).repr (y l (e (0,1))) 1 -
      (f l).repr (y l (e (1,0))) 1 * (f l).repr (y l (e (0,1))) 0 = 1 := by
  intro l
  have rev : cup l (f l 1) (f l 0) = -1 := by
    have h := alt l (f l 1 + f l 0)
    simp only [map_add, LinearMap.add_apply, alt, target, zero_add, add_zero] at h
    apply eq_neg_of_add_eq_zero_left
    first | exact h | exact (add_comm _ _).trans h
  have dec (u : Z l) : (f l).repr u 0 • f l 0 + (f l).repr u 1 • f l 1 = u := by
    simpa only [Fin.sum_univ_two] using (f l).sum_repr u
  have evalCup (u v : Z l) : cup l u v =
      (f l).repr u 0 * (f l).repr v 1 - (f l).repr u 1 * (f l).repr v 0 := by
    conv_lhs => rw [← dec u, ← dec v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      alt, target, rev, smul_eq_mul]
    ring
  rw [← evalCup, rows, firstCMLevelOne BV (m l) (layers l)]
  exact map_one lift

#print axioms cupCMRead23
end Q484.Crystal.NeroFirstCopy
