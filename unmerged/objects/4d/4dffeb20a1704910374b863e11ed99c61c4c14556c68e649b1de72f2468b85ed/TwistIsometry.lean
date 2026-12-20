import Q484.HeightFull.TwistExponential
namespace Q484.Height
open NormedSpace Q484.Mixed Filter IsUltrametricDist
variable {p : ℕ} [Fact p.Prime]

theorem twist_fact {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrp : r ^ (p-1) ≤ ‖(p : ℚ_[p])‖)
    (n : ℕ) (hn : n ≠ 0) : r ^ (n-1) ≤ ‖(n.factorial : ℚ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have hs : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.factorial_ne_zero n) p hp.ne_one
  have hf : FiniteMultiplicity p n.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,Nat.factorial_pos n⟩
  have hle : (p-1)*e < n := (Nat.mul_le_mul_left _ (hf.pow_dvd_iff_le_multiplicity.mp
    (show p^e ∣ n.factorial from ⟨m,he⟩))).trans_lt (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn)
  calc
    _ ≤ r ^ ((p-1)*e) := pow_le_pow_of_le_one hr hr1 (by omega)
    _ = _ := pow_mul r (p-1) e
    _ ≤ ‖(p : ℚ_[p])‖ ^ e := pow_le_pow_left₀ (pow_nonneg hr _) hrp _
    _ = _ := by rw [he,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,
      coprime_natCast_norm hs (hp.coprime_iff_not_dvd.mpr hm),mul_one]

theorem twist_exp_dist (x : ℚ_[p]) (hx : ‖x‖ ≤ twistRadius p) :
    ‖exp x - 1‖ = ‖x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  obtain ⟨r,hr,hr1,hrp⟩ := twist_radius_inside (p := p)
  have hxr := hx.trans_lt hr
  have hpos := hp.trans hxr
  have hs := (hasSum_nat_add_iff' 2).mpr
    (expSeries_div_hasSum_exp_of_mem_ball ℚ_[p] x (twist_exp_mem x hx))
  have h : ‖exp x - (1+x)‖ ≤ ‖x‖/r * ‖x‖ := by
    simp [Finset.sum_range_succ] at hs
    apply le_of_tendsto hs.tendsto_sum_nat.norm
    refine Eventually.of_forall fun m => ?_
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (norm_add_le_max _ _).trans (max_le ih ?_)
      have hf := twist_fact hpos.le hr1 hrp (m+2) (by omega)
      have hf' : r^(m+1) ≤ ‖((m+2).factorial : ℚ_[p])‖ := hf
      rw [norm_div,norm_pow,div_le_iff₀ ((pow_pos hpos _).trans_le hf')]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hf' (by positivity))
      rw [pow_succ r,pow_succ,pow_succ]
      calc
        _ ≤ r^m * ‖x‖ * ‖x‖ := by gcongr
        _ = _ := by field_simp
  have ht := h.trans_lt (mul_lt_of_lt_one_left hp ((div_lt_one hpos).mpr hxr))
  rw [show exp x - 1 = exp x - (1+x) + x by ring,norm_add_eq_max_of_norm_ne_norm ht.ne,
    max_eq_right ht.le]

theorem twist_exp_isometry (x y : ℚ_[p]) (hx : ‖x‖ ≤ twistRadius p)
    (hy : ‖y‖ ≤ twistRadius p) : ‖exp x - exp y‖ = ‖x-y‖ := by
  have hxy : ‖x-y‖ ≤ twistRadius p := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have he := twist_exp_plus (x-y) y hxy hy
  rw [sub_add_cancel] at he
  have h1 : ‖exp y - 1‖ < ‖(1 : ℚ_[p])‖ := by
    obtain ⟨r,hr,h1,_⟩ := twist_radius_inside (p := p)
    rw [norm_one,twist_exp_dist y hy]
    exact (hy.trans_lt hr).trans_le h1
  have hu : ‖exp y‖ = 1 := by
    simpa using (norm_add_eq_max_of_norm_ne_norm h1.ne).trans (max_eq_right h1.le)
  rw [he,← sub_one_mul,norm_mul,hu,mul_one,twist_exp_dist _ hxy]

private theorem compact_isometry_onto {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (hf : Isometry f) (x : X) : ∃ y, f y = x := by
  suffices x ∈ closure (Set.range f) by
    rwa [(isCompact_range hf.continuous).isClosed.closure_eq] at this
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => f^[n] x)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq ε hε
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self n))
  have hh : dist (f^[φ n] x) (f^[φ (n+1)] x) < ε := hn n le_rfl (n+1) (by omega)
  have he (m : ℕ) (y : X) : dist (f^[m] x) (f^[m] y) = dist x y := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hf.dist_eq,ih]
  rw [hk,add_assoc,Function.iterate_add_apply,he,
    Function.iterate_succ_apply'] at hh
  exact ⟨_,⟨_,rfl⟩,hh⟩

theorem twist_exp_surj (u : ℚ_[p]) (hu : ‖u-1‖ ≤ twistRadius p) :
    ∃ x : ℚ_[p], ‖x‖ ≤ twistRadius p ∧ exp x = u := by
  let S := Metric.closedBall (0 : ℚ_[p]) (twistRadius p)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have h (x : S) : ‖(x : ℚ_[p])‖ ≤ twistRadius p := by
    have hm : (x : ℚ_[p]) ∈ Metric.closedBall (0 : ℚ_[p]) (twistRadius p) := x.property
    rwa [Metric.mem_closedBall,dist_zero_right] at hm
  let f : S → S := fun x => ⟨exp (x : ℚ_[p]) - 1, by
    unfold S
    rw [Metric.mem_closedBall,dist_zero_right,twist_exp_dist _ (h x)]
    exact h x⟩
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (exp (x : ℚ_[p]) - 1) (exp (y : ℚ_[p]) - 1) = dist (x : ℚ_[p]) (y : ℚ_[p])
    rw [dist_eq_norm,sub_sub_sub_cancel_right,dist_eq_norm,twist_exp_isometry _ _ (h x) (h y)]
  obtain ⟨x,hx⟩ := compact_isometry_onto f hi ⟨u-1,by simpa [S,Metric.mem_closedBall] using hu⟩
  exact ⟨x,h x,sub_left_inj.mp (congrArg Subtype.val hx)⟩

end Q484.Height
