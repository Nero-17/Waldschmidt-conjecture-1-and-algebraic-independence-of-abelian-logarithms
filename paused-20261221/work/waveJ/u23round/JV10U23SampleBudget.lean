import JWord1450FractionCost
namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth
open scoped Classical NumberField
variable {X U F A : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Field F] [NumberField F]

theorem v10_sample_budget (letters : U → Matrix X X F) (s : Finset A)
    (coeff : A → F) (digits : A → List U) (corr : Matrix X X F)
    (m : ℕ) (hlen : ∀ a ∈ s, (digits a).length ≤ m)
    (D : Ideal (𝓞 F)) (hne : D ≠ ⊥) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hd : normalizedLogNorm D ≤ d * Real.log 2)
    (hk : ((1 + s.card * (Fintype.card X) ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ a)
    (hl : ∀ u i j, IdealClears D (letters u i j) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (letters u i j)‖ ≤ (2 : ℝ) ^ h)
    (hc : ∀ r ∈ s, ∃ b c : 𝓞 F, algebraMap (𝓞 F) F c ≠ 0 ∧ D ≤ Ideal.span {c} ∧
      algebraMap (𝓞 F) F c * coeff r = algebraMap (𝓞 F) F b ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F b)‖ ≤ ‖σ (algebraMap (𝓞 F) F c)‖ * (2 : ℝ) ^ h)
    (hr' : ∀ i j, ∃ b c : 𝓞 F, algebraMap (𝓞 F) F c ≠ 0 ∧ D ≤ Ideal.span {c} ∧
      algebraMap (𝓞 F) F c * corr i j = algebraMap (𝓞 F) F b ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F b)‖ ≤ ‖σ (algebraMap (𝓞 F) F c)‖ * (2 : ℝ) ^ h)
    (q t : ℕ) (P R b fieldCost sampleCost : ℝ) (hp : 0 < P) (hr : 8 ≤ R)
    (hq : (q : ℝ) ≤ P * R ^ b)
    (hf : fieldCost ≤ P * R ^ b) (hs : sampleCost ≤ P * R ^ b)
    (hw : (t : ℝ) * (((m + 2 : ℕ) : ℝ) * d + (a + ((m + 2 : ℕ) : ℝ) * h)) ≤ P * R ^ b) :
    let M := (∑ r ∈ s, coeff r • ((digits r).map letters).prod) + corr
    ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧ (∀ i j, IdealClears G (M i j)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i j, (q : ℝ) + t * (normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M i j)‖)) + fieldCost + sampleCost ≤ P * R ^ (b + 1) := by
  intro M
  obtain ⟨G,hG,hclear,hbound⟩ :=
    word1450_fraction_cost letters s coeff digits corr m hlen D hne d a h ha hh hd hk hl hc hr'
  refine ⟨G,hG,hclear,?_⟩
  intro σ i j
  have hentry := (mul_le_mul_of_nonneg_left (hbound σ i j) (Nat.cast_nonneg t : (0 : ℝ) ≤ t)).trans hw
  have hR : 0 < R := by linarith
  rw [Real.rpow_add hR, Real.rpow_one, ← mul_assoc]
  have h8 : P * R ^ b * 4 ≤ P * R ^ b * R :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold M
  exact (add_le_add (add_le_add (add_le_add hq hentry) hf) hs).trans (by linarith)
end Q484.TraceFull
