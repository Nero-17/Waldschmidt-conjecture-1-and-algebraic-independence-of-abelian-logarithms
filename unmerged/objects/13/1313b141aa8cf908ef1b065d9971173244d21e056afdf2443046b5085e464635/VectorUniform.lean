import Q484.HeightFull.VectorBudget

namespace Q484.HeightFull

variable {I : Type*} [Fintype I]

theorem vectorUniform (M : I → ℕ) (d C : I → ℝ)
    (hM : ∀ t, 0 < M t) (hd : ∀ t, 0 ≤ d t) (hC : ∀ t, 0 ≤ C t)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n : ℕ, 0 < n → ∀ t,
      Real.log (M t) + C t + d t * (3*D + 2*B + 4 + (Real.log (M t) + Real.log n)) ≤
        H * (1 + Real.log n) ∧
      ∀ r M' N' f : ℝ, 0 ≤ r → M' ≤ Real.log (M t) → N' ≤ r → f ≤ B →
        M' + d t * (3*r + 2*f + (M' + N')) ≤ H * (1 + r) ∧
        C t + d t * (3*r + 2*f + 4) ≤ H * (1 + r) := by
  classical
  have hlog (t : I) : 0 ≤ Real.log (M t) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ M t from hM t))
  let a := fun t => Real.log (M t) + C t + d t * (3*D + 2*B + 4 + Real.log (M t))
  have ha (t : I) : 0 ≤ a t := by
    unfold a
    have := hlog t
    have := hC t
    have := hd t
    positivity
  let H := ∑ t, (a t + 4*d t)
  have hs (t : I) : 0 ≤ a t + 4*d t :=
    add_nonneg (ha t) (mul_nonneg (by norm_num) (hd t))
  have hH : 0 ≤ H := Finset.sum_nonneg (fun i _ => hs i)
  refine ⟨H,hH,?_⟩
  intro n hn t
  have hn' : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))
  have ht : a t + 4*d t ≤ H :=
    Finset.single_le_sum (f := fun i => a i + 4*d i) (fun i _ => hs i) (Finset.mem_univ t)
  have h₀ : a t ≤ H := by linarith only [ht,hd t]
  have h₁ : 4*d t ≤ H := by linarith only [ht,ha t]
  have h₂ := mul_le_mul_of_nonneg_right (by linarith only [h₁,hd t] : d t ≤ H) hn'
  unfold a at h₀
  constructor
  · linarith only [h₀,h₂]
  intro r M' N' f hr hm hn₀ hf
  have h₃ := mul_le_mul_of_nonneg_right h₁ hr
  have h₄ := mul_le_mul_of_nonneg_left hf (hd t)
  have h₅ := mul_nonneg (hd t) hD
  constructor
  · linarith only [h₀,h₃,h₄,h₅,hC t,hd t,hm,
      mul_le_mul_of_nonneg_left hm (hd t),mul_le_mul_of_nonneg_left hn₀ (hd t)]
  · linarith only [h₀,h₃,h₄,h₅,hlog t,mul_nonneg (hd t) (hlog t),mul_nonneg (hd t) hr]

#print axioms vectorUniform
end Q484.HeightFull
