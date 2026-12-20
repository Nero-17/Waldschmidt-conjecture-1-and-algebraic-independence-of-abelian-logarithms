import Q484.JointCrystal.ManyPairRepl
import Q484.JointCrystal.ManyPairAtlasCorr
namespace Q484.JointCrystal
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.Signed.Direct Q484.HeightGrid Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 1250000

theorem manyPairReplPrice {F V Y : Type} [Field F] [NumberField F] [DecidableEq Y] [Fintype Y]
    (a : Matrix Y Y (MvPolynomial V F)) (π : Equiv.Perm Y) (mask : Finset Y)
    (corr lift : Matrix Y Y F) (σ : F →ₐ[ℚ] ℂ) {D : ℕ} {R B : ℝ}
    (hB : 1 ≤ B) (hR : 5 ≤ R)
    (hy : (Fintype.card Y:ℝ) ≤ (2:ℝ)^B)
    (hp : ∀ i j, (a i j).totalDegree ≤ D ∧ nodeMass σ 1 (a i j) ≤ (2:ℝ)^B)
    (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(0:ℝ)))
    (hl : ∀ i j, ‖σ (lift i j)‖ ≤ (2:ℝ)^B) :
    let repl := eraseRows mask (waveShear π a) *
      (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C
    (∀ i j, (repl i j).totalDegree ≤ D) ∧
      ∀ i, ∑ j, nodeMass σ 1 (repl i j) ≤ (2:ℝ)^(B*R) := by
  intro repl
  have hb := zero_le_one.trans hB
  have h₁ := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb
  have hc : ∀ i j, ‖σ (corr i j)‖ ≤ (2:ℝ)^B := by
    rw [manyPairAtlasCorr corr (by linarith : 0 < R) ht]
    intro i j
    rw [Matrix.one_apply]
    split <;> simp [h₁,zero_le_one.trans h₁]
  obtain ⟨hd,hm⟩ := manyPairRepl a π mask corr lift σ (by positivity) hp hc hl
  refine ⟨hd,fun i => (hm i).trans ?_⟩
  have h₂ : (2:ℝ)^B ≤ (2:ℝ)^B*((2:ℝ)^B*(2:ℝ)^B) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₁)
  calc
    _ ≤ (2:ℝ)^B * ((2:ℝ)^B*((2:ℝ)^B*(2:ℝ)^B)+(2:ℝ)^B*((2:ℝ)^B*(2:ℝ)^B)) :=
      mul_le_mul hy (add_le_add (mul_le_mul_of_nonneg_right hy (by positivity)) h₂)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← two_mul]
      rw [show (2:ℝ)*((2:ℝ)^B*((2:ℝ)^B*(2:ℝ)^B)) =
        (2:ℝ)^(1:ℝ)*((2:ℝ)^B*((2:ℝ)^B*(2:ℝ)^B)) by rw [Real.rpow_one]]
      simp only [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

#print axioms manyPairReplPrice
end Q484.JointCrystal
