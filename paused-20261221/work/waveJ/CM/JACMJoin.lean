import JACMAnalytic
import JACMGeometric

namespace Q484.JointCrystal

variable {K A : Type*} [NormedField K] [CharZero K] [CommRing A] [Algebra K A]

theorem cmGeometricLog_second (D : Derivation K A A) (v : A →ₐ[K] K)
    (X b : A) (n : ℕ) :
    ((n + 1 : ℕ) : K) * (((n + 2 : ℕ) : K) * cmGeometricLog D v X b (n + 2)) =
      -(v ((D.toLinearMap ^ n) X) / (n.factorial : K)) := by
  rw [cmGeometricLog, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
    Nat.cast_mul, Nat.cast_mul]
  have h₁ : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h₂ : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
  have hf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  <;> ring

/-- Lines 1944–1953. The two analytic derivative identities are supplied
in ordinary Taylor coefficients at the chosen point. -/
theorem cmNormalizedLog_eq_hpLog (D : Derivation K A A) (v : A →ₐ[K] K)
    (X Y b : A) (g t : K) (L Z : ℕ → K)
    (hX : D X = Y) (hY : D Y = 6 * X^2 - algebraMap K A (g/2))
    (hb : D b = X) (hinit : v b = t - Z 0)
    (hL : ∀ n : ℕ, ((n + 1 : ℕ) : K) * L (n + 1) = Z n)
    (hZ : ∀ n : ℕ, ((n + 1 : ℕ) : K) * Z (n + 1) =
      -(v ((D.toLinearMap ^ n) X) / (n.factorial : K))) :
    cmNormalizedLogCoeffs L t = cmHpLog (v X) (v Y) (v b) g := by
  have e := cmNormalizedLog_unique L Z
    (fun n => v ((D.toLinearMap ^ n) X) / (n.factorial : K))
    (cmGeometricLog D v X b) t (v b) hinit hL hZ rfl rfl
    (cmGeometricLog_second D v X b)
  exact e.symm.trans (cmGeometricLog_eq D v X Y b g hX hY hb)

end Q484.JointCrystal
