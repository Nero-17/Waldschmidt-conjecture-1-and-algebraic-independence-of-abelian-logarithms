import Mathlib

namespace Q484.ShiftU1

variable {G : Type*} [AddCommGroup G]

/-- In the cyclic closure G, the component quotient kills the same tuple
by its order. This also works when the identity component is trivial. -/
theorem component_multiple (P : G) (B : AddSubgroup G) [Finite (G ⧸ B)] :
    ∃ n : ℕ, 0 < n ∧ n • P ∈ B := by
  refine ⟨Nat.card (G ⧸ B), Nat.card_pos, ?_⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' B (Nat.card (G ⧸ B) • P) = 0
  rw [map_nsmul]
  exact card_nsmul_eq_zero'

/-- G carries the Zariski topology on the cyclic closure. Only continuity
of multiplication by n is needed, without a product topology assumption.
Divisibility on B is the geometric surjectivity of multiplication. -/
theorem component_minimal [TopologicalSpace G] (P : G)
    (dense : DenseRange (fun z : ℤ => z • P))
    (B H : AddSubgroup G) (closed : IsClosed (H : Set G))
    (n : ℕ) (multiple : n • P ∈ H)
    (cont : Continuous (fun x : G => n • x))
    (divisible : ∀ x ∈ B, ∃ y ∈ B, n • y = x) : B ≤ H := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := divisible x hx
  refine dense.induction_on (p := fun t => n • t ∈ H) y (closed.preimage cont) ?_
  intro z
  change n • (z • P) ∈ H
  rw [smul_comm]
  exact H.zsmul_mem multiple z

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem multiple_log_relations (log : G →+ V) (P : G) (n : ℕ) (hn : 0 < n)
    (L : Submodule K V) : log (n • P) ∈ L ↔ log P ∈ L := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K]
  exact L.smul_mem_iff (Nat.cast_ne_zero.mpr hn.ne')

theorem torsion_log_zero (log : G →+ V) (P : G) (n : ℕ) (hn : 0 < n)
    (h : n • P = 0) [Module ℚ V] : log P = 0 := by
  have hm := (multiple_log_relations log P n hn (⊥ : Submodule ℚ V)).mp
  simpa using hm (by simp [h])

open MvPolynomial

/-- Transport every polynomial relation in either direction over the
original coefficient field by scaling the variables. -/
theorem multiple_polynomial_relations {ι E : Type*} [Field E] [Algebra K E]
    (log : G →+ (ι → E)) (P : G) (n : ℕ) (hn : 0 < n)
    (p : MvPolynomial ι K) :
    aeval (log (n • P)) p =
      aeval (log P) (bind₁ (fun i => C (n : K) * X i) p) ∧
    aeval (log P) p =
      aeval (log (n • P)) (bind₁ (fun i => C (n : K)⁻¹ * X i) p) := by
  have h : log (n • P) = (n : K) • log P := by
    rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  have hi : (n : K)⁻¹ • log (n • P) = log P := by
    rw [h, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  constructor
  · rw [aeval_bind₁]
    apply congrArg (fun x : ι → E => aeval x p)
    ext i
    rw [h, Pi.smul_apply, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  · rw [aeval_bind₁]
    apply congrArg (fun x : ι → E => aeval x p)
    exact hi.symm.trans (by
      ext i
      rw [Pi.smul_apply, map_mul, aeval_C, aeval_X, Algebra.smul_def])

end Q484.ShiftU1
