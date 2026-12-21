import Mathlib

namespace Q484.U23Round

theorem resumeArch {ι : Type*} (s : Finset ι) (i₀ : ι)
    (w e : ι → ℝ) (D ε : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : D⁻¹ ≤ ∑ i ∈ s, w i)
    (hcenter : i₀ ∉ s)
    (he : ∀ i ∈ s, e i ≤ ε) :
    (∑ i ∈ s, w i * e i) ≤ ε * (∑ i ∈ s, w i) ∧
      D⁻¹ ≤ (∑ i ∈ s, w i) ∧ i₀ ∉ s := by
  refine ⟨?_, hmass, hcenter⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)

theorem resumeFinite {F J X : Type*} [NormedField F] [Fintype J]
    {t q : ℕ} {P : ℝ} (ξ : F) (c : J → F)
    (T : X → F) (S : J → X → F)
    (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ (P / 3))
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (herr : ∀ a : Fin t → X,
      ‖(∏ i, T (a i)) - ∑ j, c j * ∏ i, S j (a i)‖ ≤ (2 : ℝ) ^ (-P)) :
    ∀ a : Fin t → X,
      ‖ξ * ((∏ i, T (a i)) - ∑ j, c j * ∏ i, S j (a i))‖ ≤
        (2 : ℝ) ^ (-(q : ℝ)) := by
  intro a
  rw [norm_mul]
  refine (mul_le_mul hξ (herr a) (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

variable {R I J : Type*} [CommRing R] [IsDomain R]

theorem resumeDen (x : I → J → R) (d : R) (hd : d ≠ 0)
    (O : Subring R) (hx : ∀ i j, d * x i j ∈ O) (t : ℕ) :
    d ^ t ≠ 0 ∧
    ∀ i (j : Fin t → J), d ^ t * (∏ k, x i (j k)) ∈ O := by
  refine ⟨pow_ne_zero t hd, ?_⟩
  intro i j
  have h : (∏ k : Fin t, d * x i (j k)) ∈ O :=
    O.prod_mem fun k _ => hx i (j k)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using h

theorem resumeDenLocal {V : Type*} (x : I → J → R) (d : R) (hd : d ≠ 0)
    (O : V → Subring R) (hx : ∀ v i j, d * x i j ∈ O v) (t : ℕ) :
    d ^ t ≠ 0 ∧
    ∀ v i (j : Fin t → J), d ^ t * (∏ k, x i (j k)) ∈ O v := by
  exact ⟨pow_ne_zero t hd, fun v => (resumeDen x d hd (O v) (hx v) t).2⟩

end Q484.U23Round
