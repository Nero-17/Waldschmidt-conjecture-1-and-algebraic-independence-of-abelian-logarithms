import JZCMDeriv
namespace Q484.JointCrystal
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

theorem cmJet_identify (D : Derivation K A A) (v : A →ₐ[K] K)
    (X Y b : A) (g : K) (hX : D X = Y)
    (hY : D Y = 6 * X^2 - algebraMap K A (g/2)) (hb : D b = X)
    (n i j k : ℕ) :
    v ((D.toLinearMap ^ n) (X^i * Y^j * b^k)) =
      cmJet (v X) (v Y) (v b) g n i j k := by
  have step (a c d : ℕ) :
      D (X^a * Y^c * b^d) =
        (a : K) • (X^(a-1) * Y^(c+1) * b^d) +
        ((c : K)*6) • (X^(a+2) * Y^(c-1) * b^d) -
        ((c : K)*(g/2)) • (X^a * Y^(c-1) * b^d) +
        (d : K) • (X^(a+1) * Y^c * b^(d-1)) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hX, hY, hb,
      smul_eq_mul, Algebra.smul_def, map_mul, map_natCast,
      map_ofNat, pow_add]
    have castNat (m : ℕ) : algebraMap ℕ A m = (m : A) := by simpa only [Nat.cast_id] using map_natCast (algebraMap ℕ A) m
    simp only [castNat]
    ring
  induction n generalizing i j k with
  | zero => simp [cmJet]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    change v ((D.toLinearMap ^ n) (D (X^i * Y^j * b^k))) = _
    rw [step, cmJet]
    simp only [map_add, map_sub, map_smul, ih, smul_eq_mul]

theorem cmJet_actual_X (D : Derivation K A A) (v : A →ₐ[K] K)
    (X Y b : A) (g : K) (hX : D X = Y)
    (hY : D Y = 6 * X^2 - algebraMap K A (g/2)) (hb : D b = X) (n : ℕ) :
    v ((D.toLinearMap ^ n) X) = cmJet (v X) (v Y) (v b) g n 1 0 0 := by
  simpa only [pow_one, pow_zero, mul_one] using
    cmJet_identify D v X Y b g hX hY hb n 1 0 0
end Q484.JointCrystal
