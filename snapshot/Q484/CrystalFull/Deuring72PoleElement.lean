import Mathlib

namespace Q484.CrystalFull

theorem deuring72_pole_element (p : ℕ) [Fact p.Prime] {k L : Type*}
    [Field k] [NontriviallyNormedField L] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] [Algebra k L] :
    ∃ t : L, Transcendental k t ∧ 1 < ‖t‖ := by
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm L
  refine ⟨t, ?_, ht⟩
  intro h
  let F := IntermediateField.adjoin k ({t} : Set L)
  let x : F := ⟨t, IntermediateField.subset_adjoin k _ (Set.mem_singleton t)⟩
  letI : Algebra (ZMod p) F :=
    ((algebraMap k F).comp (algebraMap (ZMod p) k)).toAlgebra
  letI : IsScalarTower (ZMod p) k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic k F :=
    IntermediateField.isAlgebraic_adjoin_simple (IsAlgebraic.isIntegral h)
  haveI : Algebra.IsAlgebraic (ZMod p) F := Algebra.IsAlgebraic.trans (ZMod p) k F
  let E := IntermediateField.adjoin (ZMod p) ({x} : Set F)
  haveI : FiniteDimensional (ZMod p) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).isIntegral
  haveI : Finite E := Module.finite_of_finite (ZMod p)
  let y : E := ⟨x, IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton x)⟩
  have inj : Function.Injective (fun n : ℕ => y ^ n) := by
    intro m n e
    have eq := congrArg (fun z : E => ‖((z : F) : L)‖) e
    change ‖t ^ m‖ = ‖t ^ n‖ at eq
    rw [norm_pow, norm_pow] at eq
    exact (pow_right_strictMono₀ ht).injective eq
  haveI : Finite ℕ := Finite.of_injective _ inj
  exact not_finite ℕ

end Q484.CrystalFull
