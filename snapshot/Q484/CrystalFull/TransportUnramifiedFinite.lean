import Mathlib
namespace Q484.Crystal
open Polynomial Algebra
variable {p : ℕ} [Fact p.Prime] {B k : Type} [CommRing B] [IsDomain B]
    [Algebra ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] B]
    [Field k] [Finite k] [Algebra (ZMod p) k]
set_option maxHeartbeats 1300000

theorem transport_singleton_range {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (x : A) : (aeval (R:=R) x).range = Algebra.adjoin R {x} := by
  apply le_antisymm
  · rintro _ ⟨P,rfl⟩
    change aeval x P ∈ Algebra.adjoin R {x}
    induction P using Polynomial.induction_on' with
    | add P Q f g => rw [map_add]; exact Subalgebra.add_mem _ f g
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  · apply Algebra.adjoin_le
    intro y hy
    have e : y = x := hy
    exact ⟨X,(aeval_X x).trans e.symm⟩

theorem transport_unramified_generator (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Finite k] [Algebra (ZMod p) k] :
    ∃ a : k, ∀ z : k, ∃ P : (ZMod p)[X], aeval a P = z := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (ZMod p) k
  refine ⟨a,fun z => ?_⟩
  change z ∈ (aeval (R:=ZMod p) a).range
  rw [transport_singleton_range,← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R:=ZMod p) a),ha]
  exact IntermediateField.mem_top

theorem transport_unramified_finite (x : B) (h : IsIntegral ℤ_[p] x) :
    Module.Finite ℤ_[p] (aeval (R:=ℤ_[p]) x).range ∧
    Module.Free ℤ_[p] (aeval (R:=ℤ_[p]) x).range := by
  rw [transport_singleton_range]
  haveI := Algebra.finite_adjoin_simple_of_isIntegral h
  exact ⟨inferInstance,Module.free_of_finite_type_torsion_free'⟩
#print axioms transport_unramified_finite
end Q484.Crystal
