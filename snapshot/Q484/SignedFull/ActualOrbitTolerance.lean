import Q484.TraceNext.Tier

namespace Q484.TraceNext
open Q484.Scales Filter

theorem actualOrbitTolerance {m : ℕ} {D a E : ℝ}
    (hm : 1 ≤ (m:ℝ)) (hd : 1 ≤ D) (hr : 2 ≤ smoothR m)
    (ha : 0 < a) (hE : 0 ≤ E) (target : Option ℝ) :
    let R := smoothR m
    let P := (m:ℝ)*D^(2*a)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R)) (fun _ => x)
    (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤
      ((2:ℝ)^(Q*R^E)*(x+y)+z')/2 := by
  intro R P Q x y z'
  obtain ⟨hx,hz,hQ,_⟩ := tierBounds (E := E) (R := R) (Nat.cast_nonneg m) hd ha target
  have hr₁ : 1 ≤ R := le_trans (by norm_num) hr
  have hP : 0 ≤ P := by unfold P; positivity
  have small : (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤ x := by
    unfold x
    cases target with
    | none =>
      simp only [Option.elim,Real.rpow_two]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      have hr₂ : 2 ≤ R^2 := by nlinarith [show 2 ≤ R from hr]
      linarith only [mul_le_mul_of_nonneg_left hr₂ hP]
    | some t =>
      simp only [Option.elim]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)) hP)
  have hq : 1 ≤ Q*R^E := one_le_mul_of_one_le_of_one_le (hm.trans hQ) (Real.one_le_rpow hr₁ hE)
  have hb : 2 ≤ (2:ℝ)^(Q*R^E) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq
  have hy : 0 ≤ y := by unfold y; positivity
  refine small.trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_)
  rw [mul_comm x]
  exact (mul_le_mul hb (le_add_of_nonneg_right hy) hx (by positivity)).trans
    (le_add_of_nonneg_right hz)

theorem actualOrbitToleranceTail {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hd : Tendsto deg atTop atTop)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) :
    ∀ᶠ i in atTop, ∀ target : Option ℝ,
    let m := seq i
    let R := smoothR m
    let P := (m:ℝ)*(deg i)^(2*a)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R)) (fun _ => x)
    (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤
      ((2:ℝ)^(Q*R^E)*(x+y)+z')/2 := by
  filter_upwards [hm.eventually (eventually_ge_atTop 1), hd.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i hi hD hR
  exact actualOrbitTolerance (m := seq i) (by exact_mod_cast hi) hD hR ha hE

end Q484.TraceNext
