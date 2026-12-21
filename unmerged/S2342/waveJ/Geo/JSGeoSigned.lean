import JQGeoIdealMultiplier
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25
theorem JSGeo_min_zpow_neg {I : Type*} [Fintype I] [Nonempty I]
    (q : ℝ) (hq : 1 < q) (e : I → ℤ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => q ^ (-e i)) =
      q ^ (-(Finset.univ.sup' Finset.univ_nonempty e)) := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  have he : Finset.univ.sup' Finset.univ_nonempty e = e j := by
    apply le_antisymm _ (Finset.le_sup' e hj)
    apply Finset.sup'_le
    exact hmax
  rw [he]
  refine le_antisymm (Finset.inf'_le (fun i => q ^ (-e i)) hj) ?_
  apply Finset.le_inf'
  intro i hi
  exact zpow_le_zpow_right₀ hq.le (neg_le_neg (hmax i hi))

theorem JSGeoAbsNormRatio {K : Type} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (q : FinitePlace K → Ideal (𝓞 K))
    (e : FinitePlace K → ℤ)
    (hq : ∀ v ∈ s, 0 < (Ideal.absNorm (q v) : ℝ)) :
    (Ideal.absNorm (∏ v ∈ s, q v ^ (e v).toNat) : ℝ) /
      Ideal.absNorm (∏ v ∈ s, q v ^ (-e v).toNat) =
      ∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^ e v := by
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  have he : ((e v).toNat : ℤ) - ((-e v).toNat : ℤ) = e v := by omega
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hq v hv).ne', he]

theorem JSGeoBallCenter_mem_of_inter {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {a b : K} {r R : ℝ} (hr : r ≤ R)
    (h : ∃ x : K, v (x - a) ≤ r ∧ v (x - b) ≤ R) :
    v (a - b) ≤ R := by
  obtain ⟨x, ha, hb⟩ := h
  rw [← FinitePlace.norm_embedding_eq v, map_sub, ← dist_eq_norm] at ha hb ⊢
  rw [dist_comm] at ha
  exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (ha.trans hr) hb)

theorem JSGeo_signed_multiplier (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (w₀ : InfinitePlace K) (r : InfinitePlace K → ℝ)
    (e : FinitePlace K → I → ℤ) (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v i))
    (inter : ∀ v ∈ s, ∀ i j, ∃ x : K,
      v (x - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i) ∧
      v (x - center j v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v j))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log ((∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^
         (Finset.univ.sup' Finset.univ_nonempty (e v))) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) ∧
      ‖w₀.embedding ξ - 1 / 2‖ ≤ r w₀ ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w := by
  have pos : ∀ v ∈ s, 0 < (Ideal.absNorm (q v) : ℝ) :=
    fun v hv => zero_lt_one.trans (hq v hv)
  apply multiplier_of_signed_ball_threshold h K I s center
    (fun i v => (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) w₀ r
    (fun v => Finset.univ.sup' Finset.univ_nonempty (e v)) q pos
    (fun v hv => JSGeo_min_zpow_neg _ (hq v hv) (e v)) hr
    (fun v hv i j hij => JSGeoBallCenter_mem_of_inter v hij (inter v hv i j)) hp
  rw [JSGeoAbsNormRatio s q _ pos]
  exact ht
#print axioms JSGeo_signed_multiplier
end Q484.Refs25
