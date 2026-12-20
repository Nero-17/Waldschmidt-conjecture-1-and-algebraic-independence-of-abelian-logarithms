import Q484.Scales.Paper

namespace Q484.TraceNext
open Q484.Scales Filter
set_option maxHeartbeats 1200000

private theorem quarter_pow {x : ℝ} (h : x ≤ -2) : (2 : ℝ)^x ≤ 1/4 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h).trans ?_
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  norm_num

theorem paperSlack {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    {a z E : ℝ} (ha : 0 < a) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop, ∀ target : Option ℝ,
      let m := M i
      let R := smoothR m
      let P := (m:ℝ)*(D i)^(2*a)
      let Q := target.elim (m:ℝ) (fun _ => P)
      let x := target.elim ((2:ℝ)^(-2*P))
        (fun t => (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))))
      let y := (2:ℝ)^(-2*(m:ℝ)^3)
      let z' := target.elim ((2:ℝ)^(-P*R)) (fun _ => x)
      let δ := x+y
      let bound := (2:ℝ)^(Q*R^E)
      let noise := bound*δ+z'
      let tol := noise/2
      δ ≤ 1 ∧ (2:ℝ)^(Q*R^z) ≤ bound-noise ∧ z'/2 ≤ tol := by
  filter_upwards [hm.eventually (eventually_ge_atTop 4),
    hd.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i hm4 hd1 hr2
  intro target m R P Q x y z' δ bound noise tol
  have hm' : 4 ≤ (m:ℝ) := by unfold m; exact_mod_cast hm4
  have hr : 2 ≤ R := hr2
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hp : 4 ≤ P := hm'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd1 (by positivity)))
  have hq : 4 ≤ Q := by cases target <;> first | exact hm' | exact hp
  have hx : 0 ≤ x ∧ x ≤ 1/4 := by
    cases target with
    | none =>
      change 0 ≤ (2:ℝ)^(-2*P) ∧ (2:ℝ)^(-2*P) ≤ 1/4
      exact ⟨by positivity, quarter_pow (by linarith)⟩
    | some t =>
      have hh := Real.one_le_rpow hr1
        (show 0 ≤ max (E+3) t + 2 + 1 by linarith [le_max_left (E+3) t])
      have ht := le_mul_of_one_le_right (by linarith : 0 ≤ P) hh
      change 0 ≤ (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))) ∧
        (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))) ≤ 1/4
      exact ⟨by positivity, quarter_pow (by linarith)⟩
  have hy : 0 ≤ y ∧ y ≤ 1/4 := by
    have h3 := one_le_pow₀ (show 1 ≤ (m:ℝ) by linarith) (n := 3)
    unfold y
    exact ⟨by positivity, quarter_pow (by linarith)⟩
  have hsmall : z' ≤ 1 := by
    cases target with
    | none =>
      change (2:ℝ)^(-P*R) ≤ 1
      have ht := le_mul_of_one_le_right (by linarith : 0 ≤ P) hr1
      exact (quarter_pow (by linarith)).trans (by norm_num)
    | some t => exact hx.2.trans (by norm_num)
  have hδ : 0 ≤ δ ∧ δ ≤ 1/2 := ⟨add_nonneg hx.1 hy.1, by unfold δ; linarith [hx.2,hy.2]⟩
  have hA : 4 ≤ Q*R^z := hq.trans (le_mul_of_one_le_right
    (by linarith) (Real.one_le_rpow hr1 (by linarith)))
  have hgap : 2 + Q*R^z ≤ Q*R^E := by
    calc
      _ ≤ Q*R^(z+1) := by
        rw [Real.rpow_add hr0, Real.rpow_one, ← mul_assoc]
        linarith only [hA, mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ Q*R^z)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (by linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hgap
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_two] at hpow
  have hb : 0 ≤ bound := by unfold bound; positivity
  have h₁ := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by linarith : 0 ≤ Q*R^z)
  refine ⟨hδ.2.trans (by norm_num), ?_, ?_⟩
  · change (2:ℝ)^(Q*R^z) ≤ bound - (bound*δ + z')
    change (2:ℝ)^2 * (2:ℝ)^(Q*R^z) ≤ bound at hpow
    linarith only [hpow,h₁,hsmall,mul_le_mul_of_nonneg_left hδ.2 hb]
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hb hδ.1))
      (by norm_num)

end Q484.TraceNext
