import Q484.JointCrystal.CenterConjHalf
import Q484.JointCrystal.CenterConjBudget
import Q484.Scales.PaperDefs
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
theorem centerConjPriced (τ : F →+* ℂ) (i : K) (hi : τ (algebraMap K F i) = Complex.I)
    (fw : complexBallApproximation F) (hm : 1 ≤ m) (hr : 4 ≤ R)
    (ht : ballThreshold F ≤ (m:ℝ)) (hsz : Fintype.card P = ⌈R^31⌉₊^2)
    (d₀ deg : ℕ) (hd : d₀+7 ≤ exponent) (T : S → (Γ) → Matrix (Y) (Y) ℂ)
    (ha : ∀ s g x y, ‖T s g x y‖ ≤ (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ)))
    (hz : ∀ s g (x y : Y), x.2 ≠ y.2 → T s g x y = 0) :
    let δ := (1/2:ℝ)^(⌈Q484.Scales.precision 0 m deg * R ^ ((d₀+1:ℕ):ℝ)⌉₊/8)
    ∃ letters : S → Matrix (Y) (Y) F,
      Nonempty (CurveHalf P N g C c q embed recv m exponent R letters) ∧
      ∀ s g, ∃ E, (letters s).map (centerConjMap τ g) = T s g + E ∧
        ∀ x y, ‖E x y‖ ≤ δ := by
  intro δ
  let cut := ⌈Q484.Scales.precision 0 m deg * R ^ ((d₀+1:ℕ):ℝ)⌉₊/8
  have r1 : 1 ≤ R := by linarith
  have hpos : 0 < R := by linarith
  let X := (m:ℝ)*R^(d₀+10)
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ r1)
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  have hug : X+X ≤ m*R^(exponent+4) := calc
    _ ≤ X*R := by nlinarith
    _ = m*R^(d₀+10+1) := by unfold X; rw [pow_succ R (d₀+10),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by omega)) (by positivity)
  have hc : (cut:ℝ) ≤ m*R^(exponent+4) := by
    unfold cut Q484.Scales.precision
    rw [mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast] 
    refine le_trans (Nat.cast_le.mpr (Nat.div_le_self _ 8)) ?_
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by omega : d₀+1 ≤ d₀+10))
      (Nat.cast_nonneg m)) hx).trans hug
  have hw : 1 ≤ (2:ℝ)^X := Real.one_le_rpow (by norm_num) hx0
  have hW : 1 ≤ 2 * (2:ℝ)^X := by linarith
  have hl : Real.log (2 * (2:ℝ)^X) ≤ m*R^(exponent+4) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by norm_num)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact (add_le_add (h2.trans hx) (by simpa using mul_le_mul_of_nonneg_left h2 hx0)).trans hug
  obtain ⟨he,B,hb,h₁,h₂⟩ := centerConjBudget hm hr hW ht hc hl
  rw [← hsz] at hb
  refine centerConjHalf P N g C c q embed recv m exponent R τ i hi fw T _ B _ δ hW he ?_ hz hb h₁ h₂
  intro s g x y
  have h := ha s g x y
  rw [Real.rpow_natCast] at h
  have ht' : δ ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change ‖T s g x y‖ ≤ (2:ℝ)^X at h
  linarith
#print axioms centerConjPriced
end
end Q484.JointCrystal
