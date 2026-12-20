import Q484.JointCrystal.ManyPairReplPrice
import Q484.JointCrystal.ManyPairLiftArch
import Q484.JointCrystal.ManyPairProductJet
namespace Q484.JointCrystal
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.Signed.Direct Q484.HeightGrid Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {F V G : Type} [Field F] [NumberField F] [Fintype G] [DecidableEq G] {d J : ℕ}
local notation "Y" => (JetIndex d J × G)

theorem manyPairAtlasRepl (a : G → (Fin d → ℕ) → MvPolynomial V F)
    (π : Equiv.Perm Y) (mask : Finset Y) (corr lift : Matrix Y Y F)
    {p D : ℕ} {P H B R : ℝ} (hp : 1 < p) (hB : 1 ≤ B)
    (hR : 200+16*Real.log p ≤ R)
    (hH : H ≤ B) (hP : P ≤ B) (ht : ballThreshold F ≤ B)
    (hi : (Fintype.card Y:ℝ) ≤ (2:ℝ)^B)
    (hpoly : ∀ (σ : F →ₐ[ℚ] ℂ) y k, (∑ t, k t) ≤ J →
      (a y k).totalDegree ≤ D ∧ nodeMass σ 1 (a y k) ≤ (2:ℝ)^B)
    (hc : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(0:ℝ))) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    let X := (Fintype.card Y : ℝ)*(Real.exp (ballThreshold F)*(p:ℝ)^m/(p:ℝ)^e)^2
    let repl := eraseRows mask (waveShear π (productJet J a)) *
      (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C
    (∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ ≤ X) →
    (∀ i j, (repl i j).totalDegree ≤ D) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i, ∑ j, nodeMass σ 1 (repl i j) ≤ (2:ℝ)^(B*R^2) := by
  intro e m X repl hl
  have hr : 5 ≤ R := by linarith [Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.le)]
  have hr1 : 1 ≤ R := by linarith
  have hb := one_le_mul_of_one_le_of_one_le hB hr1
  have hx : (2:ℝ)^B + X ≤ (2:ℝ)^(B*R) := manyPairLiftArch hp hB hR hH hP ht hi
  have h1 : (2:ℝ)^B ≤ (2:ℝ)^(B*R) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_mul_of_one_le_right (zero_le_one.trans hB) hr1)
  have h2 : X ≤ (2:ℝ)^(B*R) := (le_add_of_nonneg_left (by positivity)).trans hx
  have run (σ : F →ₐ[ℚ] ℂ) := manyPairReplPrice (productJet J a) π mask corr lift σ hb hr
    (hi.trans h1) (manyPairProductJet a σ (by positivity : 0 ≤ (2:ℝ)^(B*R))
      (fun y k hk => ⟨(hpoly σ y k hk).1,(hpoly σ y k hk).2.trans h1⟩))
    hc (fun i j => (hl i j σ.toRingHom).trans h2)
  rw [sq,← mul_assoc]
  exact ⟨(run (Classical.arbitrary _)).1,fun σ => (run σ).2⟩

#print axioms manyPairAtlasRepl
end Q484.JointCrystal
