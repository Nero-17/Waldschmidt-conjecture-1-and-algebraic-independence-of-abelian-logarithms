import JWord1450FractionCost
namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth
open scoped Classical NumberField
variable {X U F A : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Field F] [NumberField F]

theorem word1450_scale_cost (letters : U → Matrix X X F) (s : Finset A)
    (coeff : A → F) (digits : A → List U) (corr : Matrix X X F)
    (m : ℕ) (hlen : ∀ a ∈ s, (digits a).length ≤ m)
    (D : Ideal (𝓞 F)) (hne : D ≠ ⊥) (d b c h : ℝ) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hh : 0 ≤ h)
    (hd : normalizedLogNorm D ≤ d * Real.log 2)
    (hs : (s.card : ℝ) ≤ (2 : ℝ) ^ b)
    (hx : (Fintype.card X : ℝ) ≤ (2 : ℝ) ^ c)
    (hl : ∀ u i j, IdealClears D (letters u i j) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (letters u i j)‖ ≤ (2 : ℝ) ^ h)
    (hc : ∀ r ∈ s, ∃ b c : 𝓞 F, algebraMap (𝓞 F) F c ≠ 0 ∧ D ≤ Ideal.span {c} ∧
      algebraMap (𝓞 F) F c * coeff r = algebraMap (𝓞 F) F b ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F b)‖ ≤ ‖σ (algebraMap (𝓞 F) F c)‖ * (2 : ℝ) ^ h)
    (hr : ∀ i j, ∃ b c : 𝓞 F, algebraMap (𝓞 F) F c ≠ 0 ∧ D ≤ Ideal.span {c} ∧
      algebraMap (𝓞 F) F c * corr i j = algebraMap (𝓞 F) F b ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F b)‖ ≤ ‖σ (algebraMap (𝓞 F) F c)‖ * (2 : ℝ) ^ h) :
    let M := (∑ r ∈ s, coeff r • ((digits r).map letters).prod) + corr
    ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧ (∀ i j, IdealClears G (M i j)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M i j)‖) ≤
          (((m + 2 : ℕ) : ℝ) * d + (1 + b + 2 * h + (m : ℝ) * (c + h))) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hpow : (Fintype.card X : ℝ) ^ m ≤ (2 : ℝ) ^ ((m : ℝ) * c) := by
    rw [mul_comm (m : ℝ) c, Real.rpow_mul_natCast htwo.le]
    exact pow_le_pow_left₀ (by positivity) hx m
  have hprod : (s.card : ℝ) * (Fintype.card X : ℝ) ^ m ≤
      (2 : ℝ) ^ (b + (m : ℝ) * c) := by
    rw [Real.rpow_add htwo]
    exact mul_le_mul hs hpow (by positivity) (by positivity)
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (b + (m : ℝ) * c) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hk : ((1 + s.card * (Fintype.card X) ^ m : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (1 + (b + (m : ℝ) * c)) := by
    push_cast
    rw [Real.rpow_add htwo, Real.rpow_one, two_mul]
    exact add_le_add hone hprod
  have he : 1 + b + 2 * h + (m : ℝ) * (c + h) =
      1 + (b + (m : ℝ) * c) + ((m + 2 : ℕ) : ℝ) * h := by
    push_cast
    ring
  rw [he]
  exact word1450_fraction_cost letters s coeff digits corr m hlen D hne d (1 + (b + (m : ℝ) * c)) h
    (by positivity) hh hd hk hl hc hr
end Q484.TraceFull
