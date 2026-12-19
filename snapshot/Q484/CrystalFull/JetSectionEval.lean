import Q484.CrystalFull.JetLongSeries

namespace Q484.CrystalFull
open PowerSeries IsLocalRing
variable {K R : Type*} [NormedField K] [IsUltrametricDist K] [CommRing R]
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1) (u : K) (hu : ‖u‖ < 1)
    (e : PowerSeries R →+* K) (ex : e X = u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (coeff n s) * u^n) (e s))

include es in
theorem jetSection_eval_C (a : R) : e (C a) = i a := by
  apply (es (C a)).unique
  refine (hasSum_ite_eq (0 : ℕ) (i a)).congr_fun ?_
  intro n
  by_cases h : n = 0 <;> simp [coeff_C,h]

include hi hu es in
theorem jetSection_eval_bound (s : PowerSeries R) : ‖e s‖ ≤ 1 := by
  rw [← (es s).tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_one₀ (hi _) (by positivity) (pow_le_one₀ (norm_nonneg _) hu.le)

include hi hu ex es in
theorem jetSection_eval_unique (f : PowerSeries R →+* K) (bound : ∀ s, ‖f s‖ ≤ 1)
    (fx : f X = u) (fc : ∀ a, f (C a) = i a) : e = f := by
  have h (n : ℕ) (s : PowerSeries R) : ‖e s - f s‖ ≤ ‖u‖^n := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_neg]
      exact max_le (jetSection_eval_bound i hi u hu e es s) (bound s)
    | succ n ih =>
      obtain ⟨t,ht⟩ := X_dvd_iff.mpr (show constantCoeff (s-C (constantCoeff s)) = 0 by simp)
      have eq : e s - f s = u * (e t - f t) := by
        conv_lhs => rw [sub_eq_iff_eq_add.mp ht]
        rw [map_add,map_add,map_mul,map_mul,ex,fx,jetSection_eval_C i u e es,fc,
          add_sub_add_right_eq_sub,mul_sub]
      rw [eq,norm_mul,pow_succ']
      exact mul_le_mul_of_nonneg_left (ih t) (norm_nonneg _)
  ext1 s
  by_contra ne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) hu
  exact (not_lt.mpr (h n s)) hn

theorem jetSection_eval_valuation (B : ValuationSubring K)
    (mem : ∀ a : K, a ∈ B ↔ ‖a‖ ≤ 1)
    (v : K) (hv : ‖v‖ < 1) (g : PowerSeries B →+* K) (gx : g X = v)
    (gs : ∀ s : PowerSeries B, HasSum (fun n : ℕ => B.toSubring.subtype (coeff n s)*v^n) (g s)) :
    ∃ (φ : PowerSeries B →+* B) (π : B →+* ResidueField (PowerSeries B)),
      (∀ s, (φ s : K) = g s) ∧ (∀ s, π (φ s) = residue (PowerSeries B) s) ∧
      (∀ a, π a ≠ 0 → IsUnit a) := by
  let j := B.toSubring.subtype
  have hj (a : B) : ‖j a‖ ≤ 1 := (mem _).mp a.property
  let φ : PowerSeries B →+* B := g.codRestrict B.toSubring
    (fun s => (mem _).mpr (jetSection_eval_bound j hj v hv g gs s))
  let π := (residue (PowerSeries B)).comp (C : B →+* PowerSeries B)
  have huπ (a : B) (ha : π a ≠ 0) : IsUnit a := by
    have h : IsUnit (C a) := (residue_ne_zero_iff_isUnit _).mp ha
    simpa using (isUnit_iff_constantCoeff.mp h)
  have zero : π (φ X) = 0 := by
    by_contra ne
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (huπ _ ne)
    have h := congrArg j ha
    rw [map_mul,map_one] at h
    have hz : ‖j (φ X)*j a‖ < 1 := by
      rw [norm_mul,show j (φ X) = v from gx]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hj a)).trans_lt hv
    rw [h,norm_one] at hz
    exact (lt_irrefl _ hz)
  refine ⟨φ,π,fun _ => rfl,?_,huπ⟩
  intro s
  have hc (a : B) : φ (C a) = a := Subtype.ext (jetSection_eval_C j v g gs a)
  have hx : residue (PowerSeries B) X = 0 := by
    by_contra ne
    have h := isUnit_iff_constantCoeff.mp ((residue_ne_zero_iff_isUnit _).mp ne)
    simpa using h
  rw [eq_X_mul_shift_add_const s,map_add,map_mul,hc,map_add,map_mul,zero,zero_mul,zero_add,
    map_add,map_mul,hx,zero_mul,zero_add]
  rfl

end Q484.CrystalFull
