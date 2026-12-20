import Q484.HeightFull.SigmaPeriods

namespace Q484.Height.ComplexFactor
noncomputable section
open Complex

variable {J : Type*} [Fintype J]

def adjustedB (B : ℂ) (h : J → ℤ) (q : J → ℂ) :=
  B + ∑ j, (h j : ℂ) * q j

def torusY (F q γ : J → ℂ) (t : ℂ) (j : J) :=
  exp (γ j) * (F j * exp (-(t * q j)))

def elliptic (A B : ℂ) (h : J → ℤ) (q F : J → ℂ) (z ζ : ℂ) :=
  exp (A * z + adjustedB B h q * ζ) * ∏ j, F j ^ (-h j)

theorem factor_row (A B : ℂ) (h : J → ℤ) (q F γ : J → ℂ) (z t ζ : ℂ)
    (hne : ∀ j, F j ≠ 0) :
    exp (A * z + B * t + ∑ j, (h j : ℂ) * γ j) =
      (∏ j, torusY F q γ t j ^ h j) * exp (adjustedB B h q * (t - ζ)) *
        elliptic A B h q F z ζ := by
  have pair : (∏ j, torusY F q γ t j ^ h j) * (∏ j, F j ^ (-h j)) =
      exp (∑ j, (h j : ℂ) * (γ j - t * q j)) := by
    rw [← Finset.prod_mul_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [torusY, zpow_neg, ← div_eq_mul_inv, ← div_zpow, Complex.exp_int_mul,
      sub_eq_add_neg, Complex.exp_add]
    congr 1
    have hj := hne j
    field_simp
  unfold elliptic
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * d * (b * c) by
        intros; ring, pair, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold adjustedB
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ j, (h j : ℂ) * (t * q j)) = (∑ j, (h j : ℂ) * q j) * t by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring]
  ring

theorem factor_character {I : Type*} [Fintype I] {K : I → Type*} [∀ i, Fintype (K i)]
    (x : ℂ) (A B z t ζ : I → ℂ) (h : ∀ i, K i → ℤ) (q F γ : ∀ i, K i → ℂ)
    (hne : ∀ i j, F i j ≠ 0) :
    exp (x + ∑ i, (A i * z i + B i * t i + ∑ j, (h i j : ℂ) * γ i j)) =
      exp x * (∏ i, ∏ j, torusY (F i) (q i) (γ i) (t i) j ^ h i j) *
        ∏ i, (exp (adjustedB (B i) (h i) (q i) * (t i - ζ i)) *
          elliptic (A i) (B i) (h i) (q i) (F i) (z i) (ζ i)) := by
  rw [Complex.exp_add, Complex.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [factor_row _ _ _ _ (F i) _ _ _ (ζ i) (hne i), mul_assoc]

def frame (S : ℂ → ℂ) (s q : J → ℂ) (z : ℂ) (j : J) :=
  s j * S (z + q j) / (S z * S (q j))

theorem frame_shift {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (hs : SigmaPeriods S Λ η) (s q : J → ℂ) (z : ℂ) (v : ℤ × ℤ) (j : J) :
    frame S s q (z + Λ v) j = frame S s q z j * exp (η v * q j) := by
  obtain ⟨k,hk,e⟩ := hs.shift v
  unfold frame
  rw [add_right_comm z (Λ v), e, e, mul_add, Complex.exp_add]
  have hn := mul_ne_zero hk (Complex.exp_ne_zero (η v * z))
  rw [show s j * (k * (exp (η v * z) * exp (η v * q j)) * S (z + q j)) =
       (k * exp (η v * z)) * (s j * S (z + q j) * exp (η v * q j)) by ring,
      mul_assoc (k * exp (η v * z)), mul_div_mul_left _ _ hn, div_mul_eq_mul_div]

theorem elliptic_period {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (hs : SigmaPeriods S Λ η) (s q : J → ℂ) (A B : ℂ) (h : J → ℤ)
    (z ζ : ℂ) (v : ℤ × ℤ) (hne : ∀ j, frame S s q z j ≠ 0)
    (hp : exp (A * Λ v + B * η v) = 1) :
    elliptic A B h q (frame S s q (z + Λ v)) (z + Λ v) (ζ + η v) =
      elliptic A B h q (frame S s q z) z ζ := by
  have hn : ∀ j, frame S s q (z + Λ v) j ≠ 0 := fun j => by
    rw [frame_shift hs]
    exact mul_ne_zero (hne j) (Complex.exp_ne_zero _)
  have hy : torusY (frame S s q (z + Λ v)) q 0 (ζ + η v) =
      torusY (frame S s q z) q 0 ζ := by
    funext j
    rw [torusY, torusY, frame_shift hs, mul_assoc (frame S s q z j), ← Complex.exp_add,
      show η v * q j + -((ζ + η v) * q j) = -(ζ * q j) by ring]
  have eq := factor_row A B h q _ 0 (z + Λ v) (ζ + η v) (ζ + η v) hn
  rw [hy, show A * (z + Λ v) + B * (ζ + η v) =
      A * z + B * ζ + (A * Λ v + B * η v) by ring,
      add_right_comm (A * z + B * ζ), Complex.exp_add, hp, mul_one,
      factor_row A B h q _ 0 z ζ ζ hne, sub_self, sub_self] at eq
  symm
  apply mul_left_cancel₀ _ eq
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
    zpow_ne_zero _ (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (hne j) (Complex.exp_ne_zero _)))) (Complex.exp_ne_zero _)

end
end Q484.Height.ComplexFactor

