import JSGeoSigned
open NumberField
open scoped Classical
namespace Q484.Refs25
theorem JUGeo_inter_family {K : Type} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (u : FinitePlace K) (ξ c : K)
    (q : FinitePlace K → Ideal (𝓞 K)) (e : FinitePlace K → Unit → ℤ)
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ)) :
    ∀ v ∈ s, ∀ i j : Unit, ∃ x : K,
      v (x - (if v = u then ξ * c else 0)) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i) ∧
      v (x - (if v = u then ξ * c else 0)) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v j) := by
  intro v hv i j
  refine ⟨if v = u then ξ * c else 0, ?_, ?_⟩
  · simpa only [sub_self, map_zero] using (zpow_pos (zero_lt_one.trans (hq v hv)) (-e v i)).le
  · simpa only [sub_self, map_zero] using (zpow_pos (zero_lt_one.trans (hq v hv)) (-e v j)).le
end Q484.Refs25
open Q484.Local Module
namespace Q484.Refs25
theorem JUGeo_lambda_zero_arch (h : FanWan52)
    (K : Type) [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (u : FinitePlace K) (ξ₀ a : K)
    (r : InfinitePlace K → ℝ) (e : FinitePlace K → ℤ)
    (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hval : ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log (((Ideal.absNorm (∏ v ∈ s, q v ^ (e v).toNat) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, q v ^ (-e v).toNat)) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧
      (∀ v ∈ s, v (x - (if v = u then ξ₀ * a else 0)) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v)) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x‖ ≤ r w := by
  let center : Unit → FinitePlace K → K := fun _ v => if v = u then ξ₀ * a else 0
  let radius : Unit → FinitePlace K → ℝ := fun _ v => (Ideal.absNorm (q v) : ℝ) ^ (-e v)
  have compat : ∀ v ∈ s, ∀ i j, radius i v ≤ radius j v →
      v (center i v - center j v) ≤ radius j v := by
    intro v hv i j hij
    exact JSGeoBallCenter_mem_of_inter v hij
      (JUGeo_inter_family s u ξ₀ a q (fun v _ => e v) hq v hv i j)
  have hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = radius i v := fun _ => hval
  have he : ∀ v ∈ s, Finset.univ.inf' Finset.univ_nonempty (fun i : Unit => radius i v) =
      (Ideal.absNorm (q v) : ℝ) ^ (-e v) := by
    intro v _
    refine le_antisymm (Finset.inf'_le (fun i : Unit => radius i v) (Finset.mem_univ ())) ?_
    apply Finset.le_inf'
    intro i _
    exact le_rfl
  have hpos : ∀ v ∈ s, 0 < (Ideal.absNorm (q v) : ℝ) := fun v hv => zero_lt_one.trans (hq v hv)
  have localEq (v : FinitePlace K) (hv : v ∈ s) :
      Finset.univ.inf' Finset.univ_nonempty (fun i : Unit => radius i v) =
        (Ideal.absNorm (q v ^ (-e v).toNat) : ℝ) / Ideal.absNorm (q v ^ (e v).toNat) := by
    rw [he v hv, map_pow, map_pow, Nat.cast_pow, Nat.cast_pow]
    have key : -e v = ((-e v).toNat : ℤ) - ((e v).toNat : ℤ) := by omega
    conv_lhs => rw [key, zpow_sub₀ (hpos v hv).ne', zpow_natCast, zpow_natCast]
  obtain ⟨ξ, ho, hi, hw⟩ := simultaneous_balls_of_ideal_threshold h K Unit s center radius (fun _ => 0) r
    (fun v => q v ^ (e v).toNat) (fun v => q v ^ (-e v).toNat)
    (fun v hv => by simp only [map_pow, Nat.cast_pow]; exact pow_pos (hpos v hv) _)
    (fun v hv => by simp only [map_pow, Nat.cast_pow]; exact pow_pos (hpos v hv) _)
    localEq hr compat (by intros; simp) hp ht

  refine ⟨ξ, ho, hi (), ?_⟩
  intro w
  simpa using hw w
#print axioms JUGeo_lambda_zero_arch
end Q484.Refs25
