import Q484.Katz.Entry77PlaceLift

namespace Q484.Katz
open Q484.Division UniformSpace NumberField IsDedekindDomain

noncomputable def entry77Abs {D K : Type} [Field D] [NormedField K] (σ : D →+* K) :
    AbsoluteValue D ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by rw [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _

theorem entry77NormEqual {D : Type} [Field D] (a b : AbsoluteValue D ℝ)
    {x : D} (ha : 1 < a x) (hb : b x = a x)
    (h : ∀ y, a y ≤ 1 ↔ b y ≤ 1) : a = b := by
  have eq : a.IsEquiv b := by
    apply AbsoluteValue.isEquiv_iff_lt_one_iff.mpr
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have hi := not_congr (h y⁻¹)
    rw [map_inv₀, map_inv₀, not_le, not_le, one_lt_inv₀ (a.pos hy), one_lt_inv₀ (b.pos hy)] at hi
    exact hi
  obtain ⟨c, _, he⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp eq
  have hc : c = 1 := by
    apply (Real.strictMono_rpow_of_base_gt_one ha).injective
    simpa only [Real.rpow_one, hb] using congrFun he x
  ext y
  simpa only [hc, Real.rpow_one] using congrFun he y

variable {Base K : Type} [Field Base] [NumberField Base] [NormedField K]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]

theorem entry77BaseNorm (σ : Base →+* K)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ball : ∀ x, ‖σ x‖ ≤ 1 ↔
      (⟨place, inferInstance, NeZero.ne place⟩ : HeightOneSpectrum (𝓞 Base)).valuation Base x ≤ 1)
    (v : ↥(primesOverFinset place (𝓞 F))) (x : Base) :
    ‖algebraMap F (receiveField F p place v) (algebraMap Base F x)‖ = ‖σ x‖ := by
  let u : HeightOneSpectrum (𝓞 Base) := ⟨place, inferInstance, NeZero.ne place⟩
  let w := vPrime (NeZero.ne place) v
  letI : w.asIdeal.LiesOver u.asIdeal := placeAbove_liesOver (NeZero.ne place) v
  let τ := (algebraMap F (receiveField F p place v)).comp (algebraMap Base F)
  suffices he : entry77Abs τ = entry77Abs σ from DFunLike.congr_fun he x
  apply entry77NormEqual _ _ (x := (p : Base)⁻¹)
  · change 1 < ‖τ _‖
    rw [map_inv₀, map_natCast, norm_inv, receive_norm_cast, inv_inv]
    exact_mod_cast hp.out.one_lt
  · change ‖σ _‖ = ‖τ _‖
    rw [map_inv₀, map_inv₀, map_natCast, map_natCast, norm_inv, norm_inv, hπ, receive_norm_cast]
  intro y
  change ‖algebraMap F (receiveField F p place v) (algebraMap Base F y)‖ ≤ 1 ↔ ‖σ y‖ ≤ 1
  rw [receive_ball, ball, ← HeightOneSpectrum.valuation_liesOver F u w y]
  exact pow_le_one_iff_of_nonneg (by positivity)
    (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal u.ne_bot).ne'

#print axioms entry77BaseNorm
end Q484.Katz
