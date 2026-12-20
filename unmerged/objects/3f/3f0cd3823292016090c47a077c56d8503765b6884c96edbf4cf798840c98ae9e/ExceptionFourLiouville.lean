import Mathlib
namespace Q484.Crystal
open NumberField
open scoped Classical nonZeroDivisors
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 800000

theorem exceptionFourNormLower {K : Type} [Field K] [NumberField K] (x : 𝓞 K)
    (hx : (x : K) ≠ 0) : 1 ≤ ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (x : K)‖ := by
  have hp : ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (x : K)‖ = |(Algebra.norm ℚ (x : K) : ℝ)| := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Real.norm_eq_abs]
    simp
    exact (Real.norm_eq_abs _).symm.trans (Rat.norm_cast_real _)
  have hn : Algebra.norm ℤ x ≠ 0 := by
    intro h
    have ht := Algebra.coe_norm_int x
    rw [h, Int.cast_zero] at ht
    exact (Algebra.norm_ne_zero_iff.mpr hx) ht.symm
  rw [hp, ← Algebra.coe_norm_int, Rat.cast_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem exceptionFourNumberRow {K : Type} [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (v : ι → K) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ (r : ι → ℤ) (B : ℝ), 1 ≤ B →
      (∀ i, ‖(r i : ℂ)‖ ≤ B) → (∑ i, (r i : ℂ) * τ (v i)) ≠ 0 →
      1 ≤ ‖∑ i, (r i : ℂ) * τ (v i)‖ * C * B^n := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ v
  choose w hw using hb
  have den : (b.val : K) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  let S := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase τ
  let c := fun σ : K →ₐ[ℚ] ℂ => 1 + ∑ i, ‖σ (w i : K)‖
  have hc (σ : K →ₐ[ℚ] ℂ) : 0 < c σ := by unfold c; positivity
  have hd := norm_pos_iff.mpr ((map_ne_zero τ).mpr den)
  refine ⟨‖τ (b.val : K)‖ * ∏ σ ∈ S, c σ,
    mul_pos hd (Finset.prod_pos (fun σ _ => hc σ)),S.card,?_⟩
  intro r B hB hr hn
  let x : 𝓞 K := ∑ i, (r i : 𝓞 K) * w i
  have ex (σ : K →ₐ[ℚ] ℂ) : σ (x : K) = ∑ i, (r i : ℂ) * σ (w i : K) := by
    change σ (algebraMap (𝓞 K) K (∑ i, (r i : 𝓞 K) * w i)) = _
    simp only [map_sum, map_mul, map_intCast]
    rfl
  have et : τ (x : K) = τ (b.val : K) * ∑ i, (r i : ℂ) * τ (v i) := by
    rw [ex,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh : (w i : K) = (b.val : K) * v i := by
      simpa only [Algebra.smul_def] using hw i
    rw [hh,map_mul,mul_left_comm]
  have hx : (x : K) ≠ 0 := fun h =>
    mul_ne_zero ((map_ne_zero τ).mpr den) hn (by rw [← et,h,map_zero])
  have hbound (σ : K →ₐ[ℚ] ℂ) : ‖σ (x : K)‖ ≤ c σ * B := by
    rw [ex]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ‖σ (w i : K)‖ * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)
      _ ≤ c σ * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by linarith)
  have h := exceptionFourNormLower x hx
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), et, norm_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun σ (_ : σ ∈ S) => norm_nonneg (σ (x : K))) (fun σ _ => hbound σ))
    (by positivity)).trans ?_)
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  exact le_of_eq (by ring)

theorem exceptionFourLiouville (v : ι → ℂ) (hv : ∀ i, IsAlgebraic ℚ (v i)) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ (r : ι → ℤ) (B : ℝ), 1 ≤ B →
      (∀ i, ‖(r i : ℂ)‖ ≤ B) → (∑ i, (r i : ℂ) * v i) ≠ 0 →
      1 ≤ ‖∑ i, (r i : ℂ) * v i‖ * C * B^n := by
  let S := Finset.univ.image v
  let K := IntermediateField.adjoin ℚ (S : Set ℂ)
  letI : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show z ∈ S from hz)
    exact (hv i).isIntegral
  letI : NumberField K := NumberField.of_module_finite K
  let w : ι → K := fun i => ⟨v i, IntermediateField.subset_adjoin ℚ (S : Set ℂ)
    (show v i ∈ S from Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  exact exceptionFourNumberRow K.val w
#print axioms exceptionFourLiouville
end Q484.Crystal
