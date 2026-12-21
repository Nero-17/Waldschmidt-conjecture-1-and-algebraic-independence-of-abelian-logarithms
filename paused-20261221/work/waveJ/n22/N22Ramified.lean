import Mathlib

namespace Q484.N22

variable {K : Type*} [Field K]

theorem normalized_lift_independent (F G : Matrix (Fin 2) (Fin 2) K) (hinv : G * F = 1)
    (R : ℕ → Matrix (Fin 2) (Fin 2) K) (N : ℕ)
    (step : ∀ h ≥ N, R (h + 1) = F * R h)
    {h k : ℕ} (hh : N ≤ h) (hk : N ≤ k) :
    G ^ h * R h = G ^ k * R k := by
  have stable (m : ℕ) (hm : N ≤ m) : G ^ m * R m = G ^ N * R N := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [step i hi, pow_succ, mul_assoc, ← mul_assoc G F, hinv, one_mul, ih]
  exact (stable h hh).trans (stable k hk).symm

theorem naturality (F G A R B S : Matrix (Fin 2) (Fin 2) K)
    (hF : IsUnit F.det) (hG : IsUnit G.det)
    (hf : F * A = A * G) (hr : R * B = A * S) (h : ℕ) :
    (F⁻¹ ^ h * R) * B = A * (G⁻¹ ^ h * S) := by
  have hi : F⁻¹ * A = A * G⁻¹ := by
    calc
      F⁻¹ * A = F⁻¹ * A * (G * G⁻¹) := by rw [Matrix.mul_nonsing_inv G hG, mul_one]
      _ = F⁻¹ * (A * G) * G⁻¹ := by simp only [mul_assoc]
      _ = A * G⁻¹ := by rw [← hf, ← mul_assoc, Matrix.nonsing_inv_mul F hF, one_mul]
  have hp : F⁻¹ ^ h * A = A * G⁻¹ ^ h := by
    induction h with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hi, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  rw [mul_assoc, hr, ← mul_assoc, hp, mul_assoc]

def ordered {G : Type*} [Monoid G] (F : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => F n * ordered F n

theorem transport {G : Type*} [Monoid G] (F P : ℕ → G) (C : G)
    (h : ∀ n, F n * P n = P (n + 1) * C) (n : ℕ) :
    ordered F n * P 0 = P n * C ^ n := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered, mul_assoc, ih, ← mul_assoc, h n, mul_assoc, ← pow_succ']

theorem transport_inv {G : Type*} [Group G] (F P : ℕ → G) (C : G)
    (h : ∀ n, F n * P n = P (n + 1) * C) (n : ℕ) :
    (P 0)⁻¹ * (ordered F n)⁻¹ = (C⁻¹) ^ n * (P n)⁻¹ := by
  simpa only [mul_inv_rev, inv_pow] using congrArg (fun x : G => x⁻¹) (transport F P C h n)

theorem matrix_orbit (q : ℕ) (t : K)
    (F P : K → Matrix (Fin 2) (Fin 2) K)
    (h : ∀ x, F x * P x = P (x ^ q) * F 0) (n : ℕ) :
    ordered (fun i => F (t ^ (q ^ i))) n * P t = P (t ^ (q ^ n)) * (F 0) ^ n := by
  simpa only [pow_zero, pow_one] using transport (fun i => F (t ^ (q ^ i)))
    (fun i => P (t ^ (q ^ i))) (F 0) (fun i => by rw [h, pow_succ q i, pow_mul]) n

end Q484.N22
