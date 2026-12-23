import JD19Perturb
namespace Q484.Tensor
theorem directionScaleE19 {P m w b : ℕ}
    (hP : P ≤ m ^ 2) (hm : 3 ≤ m) (hw : w ≤ m) (hb : b ≤ m) :
    2 * P + (w + b + m) ≤ 2 * m ^ 3 := by
  have h₂ : 3 * m ≤ m ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right m hm
  have h₃ : 3 * m ^ 2 ≤ m ^ 3 := by
    calc
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  omega

theorem directionBoundE19 {w b m P R loss : ℕ} {direction distance localization : ℝ}
    (hP : P ≤ m ^ 2) (hm : 3 ≤ m) (hw : w ≤ m) (hb : b ≤ m)
    (hd : direction ≤ distance + (w : ℝ) * Real.sqrt (b : ℝ) * m / (2 : ℝ) ^ (2 * m ^ 3))
    (hdist : distance ≤ 1 / (2 : ℝ) ^ (2 * P))
    (hloc : localization ≤ 1 / (2 : ℝ) ^ (P * R))
    (hR : 2 ≤ R) (hloss : loss + 2 ≤ P) :
    direction + localization ≤ 1 / (2 : ℝ) ^ (loss + P) :=
  directionPerturbD19 (directionScaleE19 hP hm hw hb) hd hdist hloc hR hloss
end Q484.Tensor
