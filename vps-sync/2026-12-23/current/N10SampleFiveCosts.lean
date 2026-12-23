import Q484.TraceFull.AsymSample
import Q484.Smooth.IdealNorm

namespace Q484.TraceFull
open Q484.Scales Q484.Smooth Filter NumberField
open scoped NumberField Matrix.Norms.Frobenius Classical

private theorem padCost {d l a : ℝ} (hd : 0 ≤ d) (hl : 1 ≤ l) (ha : l ≤ 2 ^ a) :
    Real.logb 2 (2 + d^2*l) ≤ 2 + (Real.logb 2 (1+d) + Real.logb 2 (1+d) + a) := by
  have hl0 : 0 ≤ l := by linarith
  have hp : (0:ℝ) < 2 := by norm_num
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
  rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_two,
    Real.rpow_logb hp (by norm_num) (by positivity : 0 < 1+d)]
  have h1 : 1 ≤ (1+d)*(1+d)*2^a :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (hl.trans ha)
  have h2 : d^2*l ≤ (1+d)*(1+d)*2^a :=
    mul_le_mul (by nlinarith) ha hl0 (by positivity)
  linarith

private theorem sampleFrob {U V : Type} [Fintype U] [Fintype V]
    (x : Matrix U V ℂ) (H : ℝ) (hx : ∀ a b, ‖x a b‖ ≤ 2^H) :
    ‖x‖ ≤ Real.sqrt (Fintype.card (U × V)) * 2^H := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : U × V, ((2:ℝ)^H)^2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hx a b) _
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]

private theorem embNonempty (F : Type) [Field F] [NumberField F] :
    (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).Nonempty := by
  rw [← Finset.card_pos, Finset.card_univ, AlgHom.card]
  exact Module.finrank_pos

theorem n10SampleFiveCosts {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (e : ℕ) (B E A : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ (U V L : Type) [Fintype U] [Fintype V] [Fintype L] [Nonempty U] [Nonempty V]
      (F : Type) [Field F] [NumberField F] (places : Finset (Ideal (𝓞 F)))
      (q t : ℕ) (P H : ℝ),
      (m n:ℝ) ≤ P → (q:ℝ) ≤ P → t ≤ (auxU k (m n))^100 →
      H ≤ P * smoothR (m n)^E →
      (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ B*(m n:ℝ)^e →
      Fintype.card (U × V) ≤ 2^(3*auxU k (m n)) → places.card ≤ Module.finrank ℚ F →
      (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*(auxU k (m n):ℝ)) →
      ∀ (sample : Ideal (𝓞 F) → L → Matrix U V F)
        (den : Ideal (𝓞 F) → L → Ideal (𝓞 F)),
      (∀ v ∈ places, ∀ i, den v i ≠ ⊥) →
      (∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b)) →
      (∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ H) →
      (∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ H) →
      ∀ v ∈ places, ∀ i,
        (q:ℝ) + t * (normalizedLogNorm (den v i) / Real.log 2) +
        Real.logb 2 (Module.finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
        t * Real.logb 2 (2 + Finset.univ.sup' (embNonempty F)
          (fun σ : F →ₐ[ℚ] ℂ => ‖(sample v i).map σ‖)) +
        Real.logb 2 (2 + (Module.finrank ℚ F : ℝ)^2 * Fintype.card L) ≤
          P * smoothR (m n) ^ (β - 1) := by
  obtain ⟨β,hβ,hs⟩ := asymSample h hk e B E A hE
  refine ⟨β+2, by linarith, ?_⟩
  filter_upwards [hs, (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (4:ℝ))]
    with n hn hr
  intro U V L _ _ _ _ _ F _ _ places q t P H hp hq ht hh hf hc hv hl
    sample den hne _hclear arch hb v hvm i
  obtain ⟨h1,h2,a,hcount,ha⟩ := hn U V L F places q t P H hp hq ht hh hf hc hv hl
  rw [AlgHom.card] at h2
  have htwo : (1:ℝ) < 2 := by norm_num
  have hden : 0 ≤ normalizedLogNorm (den v i) / Real.log 2 := by
    have hpos : 1 ≤ Ideal.absNorm (den v i) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hne v hvm i))
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hpos))
      (Nat.cast_nonneg _)) (Real.log_nonneg htwo.le)
  obtain ⟨σ,_,heq⟩ := Finset.exists_mem_eq_sup' (embNonempty F)
    (fun σ : F →ₐ[ℚ] ℂ => ‖(sample v i).map σ‖)
  rw [heq]
  have hnorm := sampleFrob ((sample v i).map σ) H (by
    intro x y
    rw [Matrix.map_apply]
    refine (le_max_right (1:ℝ) _).trans
      ((Real.logb_le_iff_le_rpow htwo (by positivity)).mp ?_)
    exact (le_add_of_nonneg_left hden).trans (arch v hvm i σ x y))
  have htn := Nat.cast_nonneg (α := ℝ) t
  have hm := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le htwo (by positivity) (add_le_add (le_refl (2:ℝ)) hnorm)) htn
  have hd := mul_le_mul_of_nonneg_left (hb v hvm i) htn
  have hz := Real.logb_nonneg htwo (le_add_of_nonneg_right
    (Real.sqrt_nonneg (Fintype.card ((Fin t → U) × (Fin t → V)))) : (1:ℝ) ≤ _)
  have hz' := mul_nonneg htn (Real.logb_nonneg htwo (htwo.le.trans
    (le_add_of_nonneg_right (show 0 ≤ Real.sqrt (Fintype.card (U × V)) * (2:ℝ)^H by positivity))))
  have hL : (1:ℝ) ≤ Fintype.card L := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty L from ⟨i⟩))
  have hpl : (1:ℝ) ≤ places.card := by
    exact_mod_cast (Finset.card_pos.mpr (show places.Nonempty from ⟨v,hvm⟩))
  have hla : (Fintype.card L : ℝ) ≤ 2^a :=
    (le_mul_of_one_le_left (by positivity) hpl).trans hcount
  have hpad := padCost (Nat.cast_nonneg (Module.finrank ℚ F)) hL hla
  have ha0 : 0 ≤ a := by
    simpa using (Real.logb_le_iff_le_rpow htwo (by norm_num : (0:ℝ)<1)).mpr (hL.trans hla)
  change 4 ≤ smoothR (m n) at hr
  have hr0 : 0 < smoothR (m n) := by linarith
  have hp0 : 0 ≤ P := (Nat.cast_nonneg _).trans hp
  have hw := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ smoothR (m n))
      (by linarith : β - 1 ≤ β)) hp0
  rw [show β+2-1 = β+1 by ring, Real.rpow_add hr0, Real.rpow_one, ← mul_assoc]
  have hfin := mul_le_mul_of_nonneg_left hr (show 0 ≤ P * smoothR (m n)^β by positivity)
  have hu : 0 ≤ (auxU k (m n):ℝ)^390 := by positivity
  linarith only [h1,h2,ha,ha0,hu,hw,hfin,hpad,hd,hm,hz,hz']

end Q484.TraceFull
