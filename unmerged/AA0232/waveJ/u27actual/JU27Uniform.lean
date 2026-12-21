import Q484.Unnumbered20.FWScalePowerActual

open Filter Asymptotics

namespace Q484.JU27Uniform

theorem smallBasis_uniform {ι : Type*} {l : Filter ι}
    {B D d m : ι → ℝ}
    (hadm : ∀ᶠ i in l, 1 ≤ B i ∧ 1 < D i ∧ D i ≤ d i ∧ d i ≤ m i)
    (hsmall : (fun i => Real.log (B i)) =o[l] (fun i => Real.log (D i))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ e : ℕ, e ≤ 9 →
      1 ≤ B i ^ e ∧ B i ^ e ≤ m i ^ ε ∧ B i ^ e ≤ d i := by
  intro ε hε
  filter_upwards [hadm, hsmall.bound (show 0 < min ε 1 / 9 by positivity)] with i hi hs
  obtain ⟨hb, hD, hd, hm⟩ := hi
  have hb' : 0 < B i := lt_of_lt_of_le zero_lt_one hb
  have hD' : 0 < D i := lt_trans zero_lt_one hD
  have hm' : 0 < m i := hD'.trans_le (hd.trans hm)
  have hlog := Real.log_nonneg hb
  have hlogD := Real.log_nonneg hD.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg hlogD] at hs
  intro e he
  have hbound : Real.log (B i ^ e) ≤ min ε 1 * Real.log (D i) := by
    rw [Real.log_pow]
    calc
      _ ≤ 9 * Real.log (B i) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast he) hlog
      _ ≤ _ := by linarith
  refine ⟨one_le_pow₀ hb, ?_, le_trans ?_ hd⟩
  · apply (Real.log_le_log_iff (pow_pos hb' e) (Real.rpow_pos_of_pos hm' ε)).mp
    rw [Real.log_rpow hm']
    exact hbound.trans (mul_le_mul (min_le_left _ _)
      (Real.log_le_log hD' (hd.trans hm)) hlogD hε.le)
  · apply (Real.log_le_log_iff (pow_pos hb' e) hD').mp
    exact hbound.trans (by simpa using
      mul_le_mul_of_nonneg_right (min_le_right ε (1 : ℝ)) hlogD)

open Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem smallBasis_actual {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hm : ∀ᶠ i in l, ((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index ≤ m i)
    (hB : (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, (∀ e : ℕ, e ≤ 9 → 1 ≤ ((p i).B : ℝ)^e ∧
      ((p i).B : ℝ)^e ≤ (m i : ℝ)^ε ∧ ((p i).B : ℝ)^e ≤
      (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) ∧
      Nonempty (EqualSideTest κ (m i) (z i) (H i)) := by
  refine Filter.Eventually.and ?_ ((fwScalePowerActual p hD hd hB).mono fun _ h => h.2)
  apply smallBasis_uniform (B := fun i => ((p i).B : ℝ)) (D := D)
    (d := fun i => (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (m := fun i => (m i : ℝ)) _ hB ε hε
  filter_upwards [hD, hd, hm] with i hi hj hk
  exact ⟨by exact_mod_cast (p i).pos, hi, hj, by exact_mod_cast hk⟩

end Q484.JU27Uniform
