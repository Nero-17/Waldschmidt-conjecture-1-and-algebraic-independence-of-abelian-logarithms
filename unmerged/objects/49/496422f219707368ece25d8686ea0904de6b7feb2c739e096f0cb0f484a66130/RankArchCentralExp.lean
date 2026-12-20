import Q484.HeightComplex.FactorModeTwist
import Q484.HeightFull.TwistValue
import Q484.HeightFull.SigmaPeriods

namespace Q484.Height
open ComplexFactor MarkedProjection Q484.Crystal
variable {I L : Type} [LinearOrder I] [Field L] [Algebra L ℂ]
    (S : ℂ → ℂ) (z t : I → ℂ) (V : PairIndex I → ℂ)
    (n : ℕ) (units : ∀ i : I, upperMarks i → Lˣ)
    (hpow : ∀ i : I, ∀ j : upperMarks i,
      algebraMap L ℂ (units i j : L) * sigmaInverse S (n • z i) (z j.val) =
        V ⟨(i,j.val),j.property⟩ ^ n)

include hpow in
theorem rankArchCentralExpOfLaw (gamma : PairIndex I → ℂ)
    (law : ∀ j, Complex.exp (gamma j - t j.val.1 * z j.val.2) = V j) :
    ∀ i : I, ∀ j : upperMarks i,
      algebraMap L ℂ (units i j : L) * sigmaInverse S (n • z i) (z j.val) =
        Complex.exp (centerExtend (n • gamma) (.inl i) j - (n • t i) * z j.val) := by
  intro i j
  rw [hpow,← law,← Complex.exp_nat_mul]
  change Complex.exp ((n : ℂ) * (gamma ⟨(i,j.val),j.property⟩ - t i * z j.val)) =
    Complex.exp (n • gamma ⟨(i,j.val),j.property⟩ - (n • t i) * z j.val)
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_sub,mul_assoc]

include hpow in
theorem rankArchCentralExp {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (hn : 0 < n) (a : PairIndex I → ℤ) :
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let gamma := fun j => twistLiftGamma row t (z ∘ col) V j + a j * twistTau
    ∀ i : I, ∀ j : upperMarks i,
      algebraMap L ℂ (units i j : L) * sigmaInverse S (n • z i) (z j.val) =
        Complex.exp (centerExtend (n • gamma) (.inl i) j - (n • t i) * z j.val) := by
  intro row col gamma
  have nz (j : PairIndex I) : V j ≠ 0 := by
    obtain ⟨⟨i,k⟩,hk⟩ := j
    have eq := hpow i ⟨k,hk⟩
    intro hz
    rw [hz,zero_pow hn.ne'] at eq
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap L ℂ).injective).mpr (units i ⟨k,hk⟩).ne_zero)
      (div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)) eq
  exact rankArchCentralExpOfLaw S z t V n units hpow gamma
    ((twistLiftGamma_iff row t (z ∘ col) V gamma nz).mpr ⟨a,fun _ => rfl⟩)

#print axioms rankArchCentralExp
end Q484.Height
