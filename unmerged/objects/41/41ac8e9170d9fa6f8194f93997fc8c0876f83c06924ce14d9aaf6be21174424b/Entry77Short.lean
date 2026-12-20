import Q484.Katz.Entry77ODE
import Q484.Katz.Entry77Gauge

namespace Q484.Katz
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1400000
variable {R K L : Type} [CommRing R] [Field K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

variable [CharZero R] [Algebra ℚ R] [Algebra K R]

theorem entry77_gauge_eval (z : R →ₐ[K] K) (x : R) :
    (entry77GaugeU x).map z = legendreShiftR (z x) := by
  have he : z (algebraMap ℚ R (1/3)) = (1:K)/3 := by
    have h : (3:R) * algebraMap ℚ R (1/3) = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using
        congrArg (algebraMap ℚ R) (show (3:ℚ)*(1/3) = 1 by norm_num)
    have h' := congrArg z h
    rw [map_mul,map_ofNat,map_one] at h'
    exact (eq_div_iff (by norm_num : (3:K) ≠ 0)).mpr ((mul_comm _ _).trans h')
  have h2 : z 2 = 2 := by rw [show (2:R) = 1+1 by norm_num,map_add,map_one]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entry77GaugeU,entry77GaugeR,legendreShiftR,he,h2] <;> ring

theorem entry77_ideal_short (hb : B.det = 1)
    (ideal : ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => B ij.1 ij.2) p = 0 ↔ legendreSLRelation L ∣ p) (t₀ t e : L)
    (D : R →+ R) (prodRule : ∀ a b, D (a * b) = D a * b + a * D b)
    (center endpoint : R →ₐ[K] K)
    (constant : ∀ a, D a = 0 → endpoint a = center a)
    (dc : ∀ a : K, D (algebraMap K R a) = 0)
    (x : R) (dx : D x = 2*x*(x-1)) (hx₀ : center x = algebraMap L K t₀)
    (hx : endpoint x = algebraMap L K t)
    (Y : Matrix (Fin 2) (Fin 2) R)
    (system : Y.map D = entry77GaugeA x * Y)
    (init : Y.map center = 1) (transport : Y.map endpoint * B = 1)
    (f g : R) (hf : D (D f) = -(x*(x-1))*f) (hg : D (D g) = -(x*(x-1))*g)
    (f0 : center f = 1) (g0 : center g = 0)
    (df0 : center (D f) = algebraMap L K e) (dg0 : center (D g) = 1) :
    endpoint f * endpoint (D g) - endpoint g * endpoint (D f) = 1 ∧
      ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![endpoint f,endpoint g;endpoint (D f),endpoint (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  let C := (legendreShiftRInv (algebraMap L K t₀)).map (algebraMap K R)
  have hC (z : R →ₐ[K] K) : C.map z = legendreShiftRInv (algebraMap L K t₀) := by
    ext i j
    exact z.commutes _
  have hm (z : R →ₐ[K] K) : (entry77GaugeU x * Y * C).map z =
      legendreShiftR (z x) * Y.map z * legendreShiftRInv (algebraMap L K t₀) := by
    rw [Matrix.map_mul,Matrix.map_mul,entry77_gauge_eval,hC]
  refine entry77_ideal_solution hb ideal t₀ t e D prodRule center.toRingHom endpoint.toRingHom constant x _
    (entry77GaugeRight D prodRule x dx Y system C (fun i j => dc _)) ?_ ?_ f g hf hg f0 g0 df0 dg0
  · change (entry77GaugeU x * Y * C).map center = _
    rw [hm,init,hx₀,mul_one,legendreShiftR_mul_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  · change (entry77GaugeU x * Y * C).map endpoint * _ * _ = _
    rw [hm,hx,Matrix.mul_assoc _ (legendreShiftRInv _),legendreShiftR_inv_mul,mul_one,
      Matrix.mul_assoc,transport,mul_one]

theorem Entry77Pure.shortSolution (h : Entry77Pure L prime B) (t₀ t e : L)
    (D : R →+ R) (prodRule : ∀ a b, D (a * b) = D a * b + a * D b)
    (center endpoint : R →ₐ[K] K)
    (constant : ∀ a, D a = 0 → endpoint a = center a)
    (dc : ∀ a : K, D (algebraMap K R a) = 0)
    (x : R) (dx : D x = 2*x*(x-1)) (hx₀ : center x = algebraMap L K t₀)
    (hx : endpoint x = algebraMap L K t)
    (Y : Matrix (Fin 2) (Fin 2) R)
    (system : Y.map D = entry77GaugeA x * Y)
    (init : Y.map center = 1) (transport : Y.map endpoint * B = 1)
    (f g : R) (hf : D (D f) = -(x*(x-1))*f) (hg : D (D g) = -(x*(x-1))*g)
    (f0 : center f = 1) (g0 : center g = 0)
    (df0 : center (D f) = algebraMap L K e) (dg0 : center (D g) = 1) :
    endpoint f * endpoint (D g) - endpoint g * endpoint (D f) = 1 ∧
      ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![endpoint f,endpoint g;endpoint (D f),endpoint (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  obtain ⟨hb,ideal⟩ := Entry77Pure.ideal L prime h
  exact entry77_ideal_short hb ideal t₀ t e D prodRule center endpoint constant dc x dx hx₀ hx
    Y system init transport f g hf hg f0 g0 df0 dg0

#print axioms entry77_ideal_short
#print axioms Entry77Pure.shortSolution
end Q484.Katz
