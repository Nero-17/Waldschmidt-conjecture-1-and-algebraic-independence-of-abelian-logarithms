import Q484.MixedFull.MarkedWeight
import Q484.MixedFull.MarkedTorusEnvelope

namespace Q484.Mixed
open Q484.Local MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 1200000

theorem markedWeightHeight (F I : Type) [Field F] [NumberField F] [Fintype I]
    {T Ω G : Type} [Fintype T] {d : ℕ} (A : ℝ)
    (χ : Ω → T → ℤ) (t : Fin d) (w : Ω → G → Fin d → ℤ)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A) (hw : ∀ u y i, |(w u y i : ℝ)| ≤ A) :
    jointEnvelope (K := F) (fun z => ∃ u y i m,
      (markedWeight I (χ u) t (fun j => (w u y j : F)) i).coeff m = z)
      (Real.log (max 1 A)) := by
  have hm : 0 < max (1 : ℝ) A := zero_lt_one.trans_le (le_max_left _ _)
  have he (u : Ω) : markedTorusLinear I F (χ u) =
      characterLayer I 1 1 (1 : T → Fˣ) (χ u) 1 := by
    simpa using markedTorusLinear_layer (I := I) (F := F) (χ u) 1
  have hzero (u : Ω) (y : G) (i : Fin d) :
      (markedWeight I (χ u) t (fun j => (w u y j : F)) i).coeff 0 = (w u y i : F) := by
    change constantCoeff (markedWeight I (χ u) t (fun j => (w u y j : F)) i) = _
    by_cases hi : i = t <;> simp [markedWeight, hi, markedTorusLinear]
  have hrest (u : Ω) (y : G) (i : Fin d) (m : (I ⊕ T) →₀ ℕ) (hn : m ≠ 0) :
      (markedWeight I (χ u) t (fun j => (w u y j : F)) i).coeff m =
      if i = t then -((characterLayer I 1 1 (1 : T → Fˣ) (χ u) 1).coeff m) else 0 := by
    rw [markedWeight, coeff_sub, coeff_C]
    by_cases hi : i = t <;> simp [hi, he, hn, Ne.symm hn]
  refine ⟨fun _ => 0, fun _ => Real.log (max 1 A), fun _ => le_rfl,
    fun _ => Real.log_nonneg (le_max_left _ _), ?_, ?_, ?_⟩
  · rintro v _ ⟨u,y,i,m,rfl⟩
    rw [Real.exp_zero]
    by_cases hn : m = 0
    · rw [hn, hzero]
      exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_intCast_le_one
        (by simp) (map_one v) (fun x => v.val.map_neg x)
    rw [hrest u y i m hn]
    split
    · change v.val (-_) ≤ 1
      rw [v.val.map_neg]
      change v _ ≤ 1
      simpa using characterLayer_finite 1 (N := 1) (by decide) (1 : T → Fˣ)
        (by simp) (χ u) 1 m v
    · simp
  · rintro v _ ⟨u,y,i,m,rfl⟩
    rw [Real.exp_log hm]
    by_cases hn : m = 0
    · rw [hn, hzero, map_intCast, Complex.norm_intCast]
      exact (hw u y i).trans (le_max_right _ _)
    rw [hrest u y i m hn]
    split
    · rw [map_neg, norm_neg]
      refine le_trans ?_ ((hχ u).trans (le_max_right _ _))
      simpa using characterLayer_arch v.embedding (N := 1) (j := 1) (by decide) le_rfl
        (1 : T → Fˣ) (by simp) (χ u) 1 m
    · simpa using hm.le
  · intro s
    simp [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized]

#print axioms markedWeightHeight
end Q484.Mixed

