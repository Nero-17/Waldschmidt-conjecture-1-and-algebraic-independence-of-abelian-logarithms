import Q484.CrystalFull.JetManyGlobal

namespace Q484.CrystalFull
theorem jetManyPrecision {p M B P L W z : ℝ} {n H : ℕ}
    (hp : 0 ≤ p) (hm : M ≤ B) (hb : 0 ≤ B)
    (hw : p ≤ (2:ℝ)^W) (hz : 0 ≤ z) (hl : z ≤ (2:ℝ)^(-L))
    (budget : W*n + 30*P ≤ L*(H+1)) :
    M * p^n * z^(H+1) ≤ (2:ℝ)^(-30*P) * B := by
  have hs : M * p^n * z^(H+1) ≤ B * ((2:ℝ)^W)^n * ((2:ℝ)^(-L))^(H+1) :=
    mul_le_mul (mul_le_mul hm (pow_le_pow_left₀ hp hw _) (by positivity) hb)
      (pow_le_pow_left₀ hz hl _) (by positivity) (by positivity)
  apply hs.trans
  rw [mul_assoc,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    mul_comm B]
  apply mul_le_mul_of_nonneg_right _ hb
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  push_cast
  linarith


theorem jetManyPrecisionCeil {p M B P L W z : ℝ} {n N : ℕ}
    (hp : 0 ≤ p) (hm : M ≤ B) (hb : 0 ≤ B)
    (hw : p ≤ (2:ℝ)^W) (hz : 0 ≤ z) (hl : z ≤ (2:ℝ)^(-L))
    (hL : 0 < L) (hW : 0 ≤ W) (hn : n ≤ N) :
    let H := ⌈(W*N + 30*P)/L⌉₊
    M * p^n * z^(H+1) ≤ (2:ℝ)^(-30*P) * B := by
  intro H
  apply jetManyPrecision hp hm hb hw hz hl
  have he : (W*N + 30*P)/L ≤ (H:ℝ) := Nat.le_ceil _
  have hh := (div_le_iff₀ hL).mp he
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (n:ℝ) ≤ N) hW
  linarith

#print axioms jetManyPrecisionCeil
end Q484.CrystalFull
