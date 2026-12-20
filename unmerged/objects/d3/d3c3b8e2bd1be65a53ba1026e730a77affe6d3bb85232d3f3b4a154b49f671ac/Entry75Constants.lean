import Mathlib
open Polynomial TensorProduct
namespace Q484.JointCrystal

private theorem fieldSmooth (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F] :
    Algebra.FormallySmooth F K := by
  obtain ⟨ι,v,hb⟩ := exists_isTranscendenceBasis' F K
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range v)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mpr hb.isAlgebraic
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hb.1

theorem entry75AlgebraicOfDZero {F K : Type} [Field F] [Field K] [Algebra F K]
    [CharZero F] {x : K} (h : KaehlerDifferential.D F K x = 0) : IsAlgebraic F x := by
  by_contra hx
  letI : Algebra F[X] K := (aeval (R := F) x).toRingHom.toAlgebra
  haveI : IsScalarTower F F[X] K := .of_algebraMap_eq fun a => ((aeval x).commutes a).symm
  haveI : FaithfulSMul F[X] K := (faithfulSMul_iff_algebraMap_injective F[X] K).mpr
    (transcendental_iff_injective.mp hx)
  letI := FractionRing.liftAlgebra F[X] K
  haveI := fieldSmooth (FractionRing F[X]) K
  haveI : Algebra.FormallySmooth F[X] (FractionRing F[X]) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors F[X])
  haveI : Algebra.FormallySmooth F[X] K := .comp _ (FractionRing F[X]) _
  have hx' : algebraMap F[X] K X = x := aeval_X x
  have hz : KaehlerDifferential.mapBaseChange F F[X] K
      ((1 : K) ⊗ₜ[F[X]] KaehlerDifferential.D F F[X] X) = 0 := by
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hx', h]
  obtain ⟨y, hy⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange F F[X] K _).mp hz
  rw [Subsingleton.elim y 0, map_zero] at hy
  have he := congrArg ((Polynomial.derivative' (R := F)).liftKaehlerDifferential.baseChange K) hy
  rw [map_zero, LinearMap.baseChange_tmul, Derivation.liftKaehlerDifferential_comp_D] at he
  change 0 = (1 : K) ⊗ₜ[F[X]] (derivative (X : F[X])) at he
  rw [derivative_X] at he
  exact zero_ne_one (α := K) (by simpa using congrArg (TensorProduct.rid F[X] K) he)

theorem entry75Constants {F K : Type} [Field F] [Field K] [Algebra F K]
    [CharZero F] [IsAlgClosed F] {x : K} (h : KaehlerDifferential.D F K x = 0) :
    ∃ c : F, algebraMap F K c = x := by
  have hm : x ∈ algebraicClosure F K := mem_algebraicClosure_iff.mpr (entry75AlgebraicOfDZero h)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F K)] at hm
  exact hm
#print axioms entry75Constants
end Q484.JointCrystal
