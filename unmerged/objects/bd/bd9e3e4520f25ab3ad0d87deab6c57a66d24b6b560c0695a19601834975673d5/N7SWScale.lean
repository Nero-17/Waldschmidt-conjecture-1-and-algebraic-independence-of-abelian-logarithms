import Q484.HeightFull.N7BasisPRCoordinates

namespace Q484.HeightFull
open MvPolynomial

theorem n7SWScale {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    (d m : K) (hd : d ≠ 0) (hm : m ≠ 0) (n : ℕ) (r : Bool → L)
    (hr : AlgebraicIndependent K r) :
    AlgebraicIndependent K (fun i => algebraMap K L ((-2/d)^n / m^2) * r i) := by
  let a : K := (-2/d)^n / m^2
  have ha : a ≠ 0 := by
    dsimp [a]
    exact div_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) hd)) (pow_ne_zero _ hm)
  let f (b : K) : MvPolynomial Bool K →ₐ[K] MvPolynomial Bool K :=
    aeval (fun i => C b * X i)
  have inv : (f a⁻¹).comp (f a) = AlgHom.id K (MvPolynomial Bool K) := by
    ext i : 1
    simp only [f, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
    change C a * (C a⁻¹ * X i) = (X i : MvPolynomial Bool K)
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have h : (aeval r).comp (f a) =
      (aeval (fun i => algebraMap K L a * r i) : MvPolynomial Bool K →ₐ[K] L) := by
    ext i
    simp [f]
  change Function.Injective
    (aeval (fun i => algebraMap K L a * r i) : MvPolynomial Bool K →ₐ[K] L)
  rw [← h]
  intro p q hpq
  have he : f a p = f a q := hr hpq
  have hh := congrArg (f a⁻¹) he
  change ((f a⁻¹).comp (f a)) p = ((f a⁻¹).comp (f a)) q at hh
  rw [inv] at hh
  exact hh

#print axioms n7SWScale
end Q484.HeightFull
