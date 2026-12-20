import Q484.Crystal.ExceptionNeroSquareTrue
import Q484.Crystal.ExceptionNeroConcrete

namespace Q484.Crystal
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]

def neroQuadraticIndex : Fin 3 → Fin 4 := ![1,0,3]

theorem exceptionNeroQuadraticRows (w : K) (i : Fin 3) :
    ((neroSquareTrueMatrices w i 0 0, neroSquareTrueMatrices w i 0 1) =
      neroConcreteNormalize (neroConcreteP w) (neroQuadraticIndex i)) ∧
    ((neroSquareTrueMatrices w i 1 0, neroSquareTrueMatrices w i 1 1) =
      neroConcreteNormalize (neroConcreteQ w) (neroQuadraticIndex i)) := by
  fin_cases i <;> norm_num [neroSquareTrueMatrices, neroQuadraticIndex,
    neroConcreteNormalize, neroConcreteP, neroConcreteQ, Matrix.smul_apply, smul_eq_mul]

theorem exceptionNeroQuadraticFill (w : K) (hw : w^2 = -3) (x y : R)
    (a b : ℕ) (hab : a+b=2) :
    x^a*y^b ∈ Submodule.span K (Set.range fun i : Fin 3 =>
      exceptionFourLinear x y (neroConcreteNormalize (neroConcreteP w) (neroQuadraticIndex i)) *
      exceptionFourLinear x y (neroConcreteNormalize (neroConcreteQ w) (neroQuadraticIndex i))) := by
  let f := fun i : Fin 3 =>
    exceptionFourLinear x y (neroConcreteNormalize (neroConcreteP w) (neroQuadraticIndex i)) *
    exceptionFourLinear x y (neroConcreteNormalize (neroConcreteQ w) (neroQuadraticIndex i))
  let S := Submodule.span K (Set.range f)
  have raw (i : Fin 3) :
      exceptionFourLinear x y (neroConcreteP w (neroQuadraticIndex i)) *
      exceptionFourLinear x y (neroConcreteQ w (neroQuadraticIndex i)) ∈ S := by
    let d := (![5,1,5,14] : Fin 4 → K) (neroQuadraticIndex i)
    have hd : d ≠ 0 := by fin_cases i <;> norm_num [d,neroQuadraticIndex]
    have lin (u : Fin 4 → K × K) :
        d • exceptionFourLinear x y (neroConcreteNormalize u (neroQuadraticIndex i)) =
          exceptionFourLinear x y (u (neroQuadraticIndex i)) := by
      change d • ((d⁻¹ * (u (neroQuadraticIndex i)).1) • x +
        (d⁻¹ * (u (neroQuadraticIndex i)).2) • y) = _
      rw [smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd,
        one_mul, one_mul]
      rfl
    have hf : f i ∈ S := Submodule.subset_span ⟨i,rfl⟩
    rw [← lin (neroConcreteP w), ← lin (neroConcreteQ w), smul_mul_assoc, mul_smul_comm]
    exact S.smul_mem _ (S.smul_mem _ hf)
  have xy : x*y ∈ S := by
    simpa [neroQuadraticIndex, neroConcreteP, neroConcreteQ, exceptionFourLinear] using raw 0
  have h3 : algebraMap K R 3 = 3 := by simpa using (map_natCast (algebraMap K R) 3)
  have h4 : algebraMap K R 4 = 4 := by simpa using (map_natCast (algebraMap K R) 4)
  have h7 : algebraMap K R 7 = 7 := by simpa using (map_natCast (algebraMap K R) 7)
  have h12 : algebraMap K R 12 = 12 := by simpa using (map_natCast (algebraMap K R) 12)
  have h13 : algebraMap K R 13 = 13 := by simpa using (map_natCast (algebraMap K R) 13)
  have h39 : algebraMap K R 39 = 39 := by simpa using (map_natCast (algebraMap K R) 39)
  have h142 : algebraMap K R 142 = 142 := by simpa using (map_natCast (algebraMap K R) 142)
  have diff : (12 : K) • (x^2-y^2) ∈ S := by
    have h := S.sub_mem (raw 1) (S.smul_mem (7:K) xy)
    convert h using 1
    norm_num [neroQuadraticIndex, neroConcreteP, neroConcreteQ, exceptionFourLinear, Algebra.smul_def, h3,h4,h7,h12,h13,h39,h142]
    ring
  have sum : (-39*w) • (x^2+y^2) ∈ S := by
    have h := S.sub_mem (raw 2) (S.smul_mem (142:K) xy)
    convert h using 1
    have e : (algebraMap K R w)^2 = -3 := by rw [← map_pow, hw, map_neg, h3]
    norm_num [neroQuadraticIndex, neroConcreteP, neroConcreteQ, exceptionFourLinear, Algebra.smul_def, h3,h4,h7,h12,h13,h39,h142]
    linear_combination -9*x*y*e
  have cancel (c : K) (hc : c ≠ 0) (z : R) (hz : c • z ∈ S) : z ∈ S := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using S.smul_mem c⁻¹ hz
  have wn : w ≠ 0 := by intro he; rw [he] at hw; norm_num at hw
  have d := cancel 12 (by norm_num) _ diff
  have t := cancel (-39*w) (mul_ne_zero (by norm_num) wn) _ sum
  change x^a*y^b ∈ S
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl | rfl | rfl
  · have : b = 2 := by omega
    rw [this, pow_zero, one_mul]
    apply cancel 2 (by norm_num)
    convert S.sub_mem t d using 1
    rw [two_smul]
    ring
  · have : b = 1 := by omega
    simpa [this] using xy
  · have : b = 0 := by omega
    rw [this, pow_zero, mul_one]
    apply cancel 2 (by norm_num)
    convert S.add_mem t d using 1
    rw [two_smul]
    ring

#print axioms exceptionNeroQuadraticFill
end Q484.Crystal

