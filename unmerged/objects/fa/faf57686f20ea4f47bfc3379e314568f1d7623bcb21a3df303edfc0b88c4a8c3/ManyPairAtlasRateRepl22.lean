import Q484.JointCrystal.ManyPairAtlasReplCorrected22
import Q484.PositiveSection.LetterRates
namespace Q484.JointCrystal
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.Signed.Direct Q484.HeightGrid Q484.Readout MvPolynomial NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 8192
variable {F V G : Type} [Field F] [NumberField F] [Fintype G] [DecidableEq G] {d J : ℕ}
local notation "Y" => (JetIndex d J × G)

theorem manyPairAtlasRateRepl22 (a : G → (Fin d → ℕ) → MvPolynomial V F)
    (σ₀ : F →ₐ[ℚ] ℂ) (π : Equiv.Perm Y) (mask : Finset Y) (corr lift : Matrix Y Y F)
    {p D : ℕ} {P H B R : ℝ} (hp : 1 < p) (hB : 1 ≤ B)
    (hR : 200+16*Real.log p ≤ R)
    (hH : H ≤ B) (hP : P ≤ B) (ht : ballThreshold F ≤ B)
    (hi : (Fintype.card Y:ℝ) ≤ (2:ℝ)^B)
    (hpoly : ∀ (σ : F →ₐ[ℚ] ℂ) y k, (∑ t, k t) ≤ J →
      (a y k).totalDegree ≤ D ∧ nodeMass σ 1 (a y k) ≤ (2:ℝ)^B)
    {Base Ξ : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (Z : Ξ → Matrix Y Y F) {W : ℝ}
    (rate : Q484.PositiveSection.letterRates prime place W
      (fun i : Option Ξ => Option.elim i 1 Z * corr))
    (hw : W ≤ B * R) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    let X := (Fintype.card Y : ℝ)*(Real.exp (ballThreshold F)*(p:ℝ)^m/(p:ℝ)^e)^2
    let repl := eraseRows mask (waveShear π (productJet J a)) *
      (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C
    (∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ ≤ X) →
    (∀ i j, (repl i j).totalDegree ≤ D) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i, ∑ j, nodeMass σ 1 (repl i j) ≤ (2:ℝ)^(B*R^2) := by
  refine manyPairAtlasReplCorrected22 a σ₀ π mask corr lift hp hB hR hH hP ht hi hpoly ?_
  intro σ i j
  have h := rate.2.1 σ.toRingHom none i j
  simp only [Option.elim_none, Matrix.one_mul] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw)

#print axioms manyPairAtlasRateRepl22
end Q484.JointCrystal
