import Mathlib
open Matrix
namespace Q484.JUNRankGram
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]
theorem gramUnit (b : Module.Basis ι K L) :
    IsUnit (Algebra.traceMatrix K (⇑b)).det := by
  exact isUnit_iff_ne_zero.mpr (Algebra.discr_not_zero_of_basis K b)
theorem traceCoordinates (b : Module.Basis ι K L) (x : L) :
    (Algebra.traceMatrix K (⇑b)) *ᵥ (fun j => b.repr x j) =
      fun i => Algebra.trace K L (b i * x) := by
  funext i
  change (∑ j, Algebra.trace K L (b i * b j) * b.repr x j) = Algebra.trace K L (b i * x)
  conv_rhs => rw [← b.sum_repr x]
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
theorem recover (b : Module.Basis ι K L) (x : L) :
    (Algebra.traceMatrix K (⇑b))⁻¹ *ᵥ (fun i => Algebra.trace K L (b i * x)) =
      fun j => b.repr x j := by
  rw [← traceCoordinates b x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (gramUnit b), Matrix.one_mulVec]
end Q484.JUNRankGram
