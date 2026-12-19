import Q484.Crystal.Legendre

namespace Q484.Katz
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

noncomputable def entry77D (t : PowerSeries K) : PowerSeries K →+ PowerSeries K where
  toFun a := 2*t*(t-1)*derivative a
  map_zero' := by simp
  map_add' := by intro a b; rw [map_add,mul_add]

theorem entry77D_prod (t a b : PowerSeries K) :
    entry77D t (a*b) = entry77D t a * b + a * entry77D t b := by
  change 2*t*(t-1)*derivative (a*b) =
    2*t*(t-1)*derivative a*b + a*(2*t*(t-1)*derivative b)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem entry77_eq_constant {t : PowerSeries K} (ht : t*(t-1) ≠ 0)
    {a : PowerSeries K} (ha : entry77D t a = 0) :
    a = C (constantCoeff a) := by
  change 2*t*(t-1)*derivative a = 0 at ha
  rw [mul_assoc 2 t (t-1)] at ha
  have h2 : (2 : PowerSeries K) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    simpa only [map_ofNat,map_zero] using congrArg (constantCoeff (R := K)) h
  have hd := (mul_eq_zero.mp ha).resolve_left (mul_ne_zero h2 ht)
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    have h := congrArg (coeff n) hd
    rw [coeff_derivative,map_zero] at h
    have hc := (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
    simpa [coeff_C] using hc

theorem entry77_constant {t : PowerSeries K} (ht : t*(t-1) ≠ 0)
    (center endpoint : PowerSeries K →+* K)
    (agree : ∀ c : K, endpoint (C c) = center (C c)) :
    ∀ a, entry77D t a = 0 → endpoint a = center a := by
  intro a ha
  rw [entry77_eq_constant ht ha]
  exact agree _

theorem entry77_subalgebra_constant (R : Subalgebra K (PowerSeries K))
    {t : PowerSeries K} (ht : t*(t-1) ≠ 0) (D : R →+ R)
    (action : ∀ a : R, (D a : PowerSeries K) = 2*t*(t-1)*derivative (a : PowerSeries K))
    (center endpoint : R →+* K)
    (agree : ∀ c : K, endpoint (algebraMap K R c) = center (algebraMap K R c)) :
    ∀ a, D a = 0 → endpoint a = center a := by
  intro a ha
  have hz : entry77D t (a : PowerSeries K) = 0 := by
    change 2*t*(t-1)*derivative (a : PowerSeries K) = 0
    rw [← action,ha]
    rfl
  have he : a = algebraMap K R (constantCoeff (a : PowerSeries K)) :=
    Subtype.ext (entry77_eq_constant ht hz)
  rw [he]
  exact agree _

theorem entry77_subalgebra_wronskian (R : Subalgebra K (PowerSeries K))
    (t : R) (ht : (t : PowerSeries K)*((t : PowerSeries K)-1) ≠ 0) (D : R →+ R)
    (action : ∀ a : R, (D a : PowerSeries K) =
      2*(t : PowerSeries K)*((t : PowerSeries K)-1)*derivative (a : PowerSeries K))
    (center endpoint : R →+* K)
    (agree : ∀ c : K, endpoint (algebraMap K R c) = center (algebraMap K R c))
    (f g : R) (hf : D (D f) = -(t * (t-1)) * f) (hg : D (D g) = -(t * (t-1)) * g)
    (f0 : center f = 1) (g0 : center g = 0) (dg0 : center (D g) = 1) :
    endpoint f * endpoint (D g) - endpoint g * endpoint (D f) = 1 := by
  have prodRule : ∀ a b, D (a*b) = D a * b + a * D b := by
    intro a b
    apply Subtype.ext
    change (D (a*b) : PowerSeries K) =
      (D a : PowerSeries K) * (b : PowerSeries K) + (a : PowerSeries K) * (D b : PowerSeries K)
    rw [action,action,action]
    rw [show ((a*b : R) : PowerSeries K) = (a : PowerSeries K)*(b : PowerSeries K) from rfl,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  exact Q484.Crystal.legendre_wronskian D prodRule center endpoint
    (entry77_subalgebra_constant R ht D action center endpoint agree) f g t hf hg f0 g0 dg0

#print axioms entry77_constant
#print axioms entry77_subalgebra_constant
#print axioms entry77_subalgebra_wronskian
end Q484.Katz
