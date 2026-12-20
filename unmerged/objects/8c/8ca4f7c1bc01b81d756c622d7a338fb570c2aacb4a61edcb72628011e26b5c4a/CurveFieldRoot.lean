import Q484.SingleCrystal.CurveFieldUnique
namespace Q484.JointCrystal
open Q484.Division

theorem curveFieldRoot {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsGalois K L]
    [IsAlgClosed L] [CharZero L] [Algebra L ℂ] {G : Type} [AddCommGroup G]
    [DistribMulAction (L ≃ₐ[K] L) G] (M : IntermediateField K L)
    (N : ℕ) [NeZero N] (Q : G) (h : M.fixingSubgroup ≤ divStabilizer K L N Q)
    (τ : M →ₐ[ℚ] ℂ) (agree : ∀ z : M, τ z = algebraMap L ℂ z.val) :
    ∃ ζ : M, ζ ^ N = 1 ∧ τ ζ = ZMod.stdAddChar (1 : ZMod N) := by
  have pw (m : ℕ) : (ZMod.stdAddChar (1 : ZMod N)) ^ m = ZMod.stdAddChar (m : ZMod N) := by
    induction m with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ m ih => rw [Nat.cast_succ, AddChar.map_add_eq_mul, pow_succ, ih]
  obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L N
  have hs : IsPrimitiveRoot (algebraMap L ℂ a) N := ha.map_of_injective (algebraMap L ℂ).injective
  obtain ⟨j,_,hj⟩ := hs.eq_pow_of_pow_eq_one
    (show (ZMod.stdAddChar (1 : ZMod N)) ^ N = 1 by rw [pw, ZMod.natCast_self, AddChar.map_zero_eq_one])
  have hn : (a ^ j) ^ N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ha.pow_eq_one, one_pow]
  have mem : a ^ j ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact (mem_divStabilizer.mp (h hg)).2.2 _ hn
  refine ⟨⟨a ^ j,mem⟩,Subtype.ext hn,?_⟩
  rw [agree]
  exact (map_pow (algebraMap L ℂ) a j).trans hj

#print axioms curveFieldRoot
end Q484.JointCrystal
