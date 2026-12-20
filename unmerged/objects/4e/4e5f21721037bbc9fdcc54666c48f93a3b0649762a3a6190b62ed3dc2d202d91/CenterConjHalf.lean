import Q484.JointCrystal.CenterUniformHalf
import Q484.JointCrystal.CenterConjRound
namespace Q484.JointCrystal
open NumberField Q484.Local Q484.MovingCompare
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {F S I D J A : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype S] (P : Type) [Fintype P] [DecidableEq P] [Nonempty P]
    (N g C c q : ℕ) (embed : (J → A) ↪ I) (recv : Finset (FinitePlace F))
    (m exponent : ℕ) (R : ℝ)
local notation "Y" => D × Multiplicative I
variable {K : Type} [Field K] [Algebra K F]
local notation "Γ" => F ≃ₐ[K] F
theorem centerConjHalf (τ : F →+* ℂ) (i : K) (hi : τ (algebraMap K F i) = Complex.I)
    (fw : complexBallApproximation F)
    (T : S → (Γ) → Matrix (Y) (Y) ℂ) (bits B : ℕ) (W ε : ℝ) (hW : 1 ≤ W)
    (he : Real.exp (ballThreshold F) ≤ 2^bits * ε)
    (ha : ∀ s g x y, ‖T s g x y‖ + ε ≤ W)
    (hz : ∀ s g (x y : Y), x.2 ≠ y.2 → T s g x y = 0)
    (hb : ballThreshold F + Fintype.card P * (bits * Real.log 2 + Real.log W) ≤ B * Real.log 2)
    (h₁ : (bits * Real.log 2 + Real.log W) / Real.log 2 ≤ m*R^(exponent+72))
    (h₂ : (B:ℝ) ≤ m*R^(exponent+72)) :
    ∃ letters : S → Matrix (Y) (Y) F,
      Nonempty (CurveHalf P N g C c q embed recv m exponent R letters) ∧
      ∀ s g, ∃ E, (letters s).map (centerConjMap τ g) = T s g + E ∧
        ∀ x y, ‖E x y‖ ≤ ε := by
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_right ((Real.exp_pos _).le.trans he) (by positivity)
  choose a hf hw hg using fun s x y => centerConjRound τ i hi fw
    (fun g => T s g x y) (A:=W-ε) (fun g => le_sub_iff_add_le.mpr (ha s g x y)) bits he
  let letters := fun s => Matrix.of fun x y : Y => if x.2 = y.2 then a s x y else 0
  refine ⟨letters,centerUniformHalf P N g C c q embed recv m exponent R letters bits B W hW
    ?_ ?_ ?_ hb h₁ h₂,?_⟩
  · intro v s x y
    simp only [letters,Matrix.of_apply]
    split
    · exact hf s x y v
    · simp
  · intro v s x y
    simp only [letters,Matrix.of_apply]
    split
    · exact (hw s x y v).trans (sub_add_cancel W ε).le
    · simp [zero_le_one.trans hW]
  · intro s x y h
    exact if_neg h
  · intro s g
    refine ⟨(letters s).map (centerConjMap τ g) - T s g, by abel,?_⟩
    intro x y
    simp only [Matrix.sub_apply,Matrix.map_apply,letters,Matrix.of_apply]
    split
    · exact hg s x y g
    · rename_i h
      simpa [hz s g x y h] using hε
#print axioms centerConjHalf
end
end Q484.JointCrystal
