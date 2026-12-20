import Q484.Quant.StationMultiplier
import Q484.Quant.StationReceive

namespace Q484.SingleCrystal
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Upper

set_option maxHeartbeats 1200000 in
theorem stationXi {F Base J : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [Fintype J]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (fw : complexBallApproximation F) (q prec : ℕ) (e : Ideal (𝓞 F) → ℕ)
    (b : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val)
    (P : ℝ) (hP : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ)^P)
    (d : 𝓞 F) (hd : d ≠ 0) (A : J → F)
    (hclear : ∀ j, ∃ z : 𝓞 F, algebraMap (𝓞 F) F d * A j = algebraMap (𝓞 F) F z)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ (algebraMap (𝓞 F) F d)‖) /
        (Module.finrank ℚ F : ℝ) ≤ -(prec : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (t : ℕ)
    (B charge : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (hB : ∀ v, 1 ≤ B v)
    (hcst : ∀ v, (2 : ℝ)^P * (B v * B v ^ t) ≤ (2 : ℝ)^charge v) :
    ∃ ξ : F, (∀ v, ‖algebraMap F (receiveField F p place v) ξ‖ ≤ (2 : ℝ)^P) ∧
      (∀ m : Ideal (𝓞 F), m.IsMaximal → m ∉ primesOverFinset place (𝓞 F) →
        ∃ u : 𝓞 F, u ∉ m ∧ algebraMap (𝓞 F) F u * ξ ∈ shiftIdeal q A) ∧
      (∀ v, ‖algebraMap F (receiveField F p place v) ξ‖ * (B v * B v ^ t) ≤ (2 : ℝ)^charge v) ∧
      ∀ τ : F →ₐ[ℚ] ℂ, ‖τ ξ - originalCenter σ₀ τ‖ ≤ (2 : ℝ)^(-(prec : ℤ)) := by
  have hint (v : ↥(primesOverFinset place (𝓞 F))) (z : 𝓞 F) :
      ‖algebraMap F (receiveField F p place v) (algebraMap (𝓞 F) F z)‖ ≤ 1 :=
    (receive_localRing F p place v _).mpr (nodeRing_mem F v.val z)
  let s := primesOverFinset place (𝓞 F)
  have hn := receive_places_ne_bot F place
  have hs := receive_places_maximal F place
  obtain ⟨ξ,hξ,hcenter⟩ := scaledCover (centeredDiscCover_of_fw fw) _
    (enlargedIdeal_ne_zero q s e hn) prec _ ((IsFractionRing.injective (𝓞 F) F).ne hd) hc σ₀
  obtain ⟨η,hη,rfl⟩ := enlarged_member q s e ξ hξ
  have hH : (∏ v ∈ s, v ^ e v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => pow_ne_zero _ (hn v hv)
  have hout := original_outside q s e hs hH (nodeRing F) (nodeRing_loc F) η hη
  have hlocal (v : ↥s) :
      ‖algebraMap F (receiveField F p place v) (2 ^ q * η * algebraMap (𝓞 F) F d)‖ ≤
        (2 : ℝ)^P := by
    have hηv := original_inside s e hs hH η hη v.val v.property
      (algebraMap F (receiveField F p place v)) (hint v) (receive_unit F p place v)
      (b v) (hb v) P (hP v)
    have ht := hint v (2^q)
    rw [map_pow, map_ofNat] at ht
    rw [map_mul, norm_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (hint v d)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hηv)
  refine ⟨_, hlocal, ?_, ?_, ?_⟩
  · intro m hm hs
    obtain ⟨r,hr,he⟩ := hout m hm hs
    obtain ⟨u,hu,z,hz⟩ := nodeRing_frac F m hm r hr
    refine ⟨u,hu,(mem_shiftIdeal q A _).mpr ?_⟩
    intro j
    obtain ⟨w,hw⟩ := hclear j
    refine ⟨z*w, ?_⟩
    rw [he, map_mul, ← hz, ← hw]
    ring

  · intro v
    have hb0 : 0 ≤ B v := zero_le_one.trans (hB v)
    exact (mul_le_mul_of_nonneg_right (hlocal v) (by positivity : 0 ≤ B v * B v ^ t)).trans (hcst v)
  · intro τ
    change ‖τ (2 ^ q * η * algebraMap (𝓞 F) F d) - halfCenter σ₀ τ‖ ≤ _
    simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      zpow_neg, zpow_natCast] using hcenter τ

end Q484.SingleCrystal
