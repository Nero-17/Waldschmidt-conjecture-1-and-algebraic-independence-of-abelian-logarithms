import Q484.Crystal.ExceptionNeroCupDetTower23
import Q484.Crystal.ExceptionNeroFirstCMLevelNatPD

namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing Module

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]

theorem cupNatLayer23 (A : Matrix (Fin 2) (Fin 2) BV)
    (layers : ∀ n : ℕ, let q := algebraMap BV (firstCMLevelRing BV n);
      CupLayerColumns23 (q (A 0 0),q (A 1 0)) (q (A 0 1),q (A 1 1))) :
    A 0 0 * A 1 1 - A 1 0 * A 0 1 = 1 := by
  apply firstCMLevelOne BV
  intro n
  rw [map_sub,map_mul,map_mul]
  exact cupLayerColumns23_det (layers n)

theorem cupNatRows23 {K H ι : Type} [Field K] [AddCommGroup H] [Module K H]
    {Z : ι → Type} [∀ l, AddCommGroup (Z l)] [∀ l, Module K (Z l)]
    (f : ∀ l, Basis (Fin 2) K (Z l)) (y : ∀ l, H ≃ₗ[K] Z l)
    (e : (K × K) ≃ₗ[K] H) (σ : BV →+* K)
    (A : ι → Matrix (Fin 2) (Fin 2) BV)
    (one : ∀ l i, (f l).repr (y l (e (1,0))) i = σ (A l i 0))
    (two : ∀ l i, (f l).repr (y l (e (0,1))) i = σ (A l i 1))
    (layers : ∀ l (n : ℕ), let q := algebraMap BV (firstCMLevelRing BV n);
      CupLayerColumns23 (q (A l 0 0),q (A l 1 0)) (q (A l 0 1),q (A l 1 1))) :
    ∀ l, (f l).repr (y l (e (1,0))) 0 * (f l).repr (y l (e (0,1))) 1 -
      (f l).repr (y l (e (1,0))) 1 * (f l).repr (y l (e (0,1))) 0 = 1 := by
  intro l
  have h := congrArg σ (cupNatLayer23 BV (A l) (layers l))
  rw [map_sub,map_mul,map_mul,map_one] at h
  simp only [one,two]
  exact h

#print axioms cupNatLayer23
#print axioms cupNatRows23
end Q484.Crystal.NeroFirstCopy
