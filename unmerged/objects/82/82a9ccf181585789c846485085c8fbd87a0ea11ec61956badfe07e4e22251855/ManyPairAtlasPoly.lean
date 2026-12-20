import Q484.JointCrystal.ManyPairQPrice
import Q484.JointCrystal.ManyPairSymbolicScale
import Q484.JointCrystal.ManyPairSymbolicSplit
import Q484.JointCrystal.ManyPairSymbolicFixed
import Q484.HeightFull.MarkedProjection
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightGrid Q484.Readout MvPolynomial NumberField
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {ι V K : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (h : Fin n ≃ Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [NumberField K] (g₂ : Option ι × Fin 2 → K)

local notation "Labels" => (fun _ : Option ι × Fin 2 => Empty)


open Q484.Scales Filter Q484.Signed.Direct

theorem manyPairAtlasPoly {m D : ℕ → ℕ} (paper : PaperScale m D)
    {k d₀ : ℕ} (hk : 0 < k) (hd₀ : k+75 ≤ d₀) {a r : ℝ} (ha : 0 ≤ a)
    (hr : ((d₀+3:ℕ):ℝ)+135 ≤ r) :
    ∃ E : ℕ, ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let J := m i*⌈R⌉₊^(k+65)
    let prec := precision a (m i) (D i)
    let W := prec*R^r
    let M := ⌈prec*R^((d₀+1:ℕ):ℝ)⌉₊
    let d := ((1+1) * (1+1+2) + 2) * (M+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M) * Real.exp (0 * prec) + 2
    ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
      (q : MvPolynomial (Unit × P Labels) K) (v : Unit → P Labels → F)
      (σ : F →ₐ[ℚ] ℂ), q.totalDegree ≤ d →
      (∀ (ψ : K →+* ℂ) j, ‖ψ (q.coeff j)‖ ≤ bound) →
      (∀ (w : InfinitePlace F) j, ‖w.embedding (ratio v j)‖ ≤ Real.exp (R^132)) →
      ((J*E:ℕ):ℝ) ≤ W ∧ ∀ l : Fin n → ℕ, (∑ j, l j) ≤ J →
      let p := manyPairSymbolicJet (denom Labels) (manyPairSymbolicW h lift F g₂)
        (fun _ : Unit => q) v () l
      p.totalDegree ≤ J*E ∧ nodeMass σ 1 p ≤ (2:ℝ)^W := by
  obtain ⟨E,ev⟩ := manyPairSymbolicMoving h lift g₂ paper hk ha
    (Nat.cast_nonneg (α:=ℝ) (d₀+3)) hr
  refine ⟨E,?_⟩
  filter_upwards [ev,(smooth_top.comp paper.m_top).eventually
    (eventually_ge_atTop (50+(Fintype.card (Unit × P Labels):ℝ)+(2:ℝ)^(k+65))),
    paper.m_top.eventually (eventually_ge_atTop 1),paper.D_top.eventually (eventually_ge_atTop 1)]
    with i run hR hm hD
  intro R J prec W M d bound F _ _ _ q v σ hd hc hx
  change 50+(Fintype.card (Unit × P Labels):ℝ)+(2:ℝ)^(k+65) ≤ R at hR
  have hr50 : 50 ≤ R := by linarith [show 0 ≤ (2:ℝ)^(k+65) by positivity]
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hp : (m i:ℝ) ≤ prec := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hprec : 1 ≤ prec := (show 1 ≤ (m i:ℝ) by exact_mod_cast hm).trans hp
  let T := prec*R^((d₀+1:ℕ):ℝ)
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le hprec (Real.one_le_rpow hr1 (by positivity))
  have hv : (Fintype.card (Unit × P Labels):ℝ) ≤ R := by
    linarith [show 0 ≤ (2:ℝ)^(k+65) by positivity]
  have ht' : prec*R^((d₀+3:ℕ):ℝ) = T*R^2 := by
    unfold T
    rw [Real.rpow_natCast,Real.rpow_natCast,mul_assoc,← pow_add]
  have hj : (J:ℝ) ≤ prec*R^((d₀+3:ℕ):ℝ) := by
    unfold J
    rw [Nat.cast_mul,Nat.cast_pow,Real.rpow_natCast]
    refine mul_le_mul hp ?_ (by positivity) (by linarith)
    have hceil : (⌈R⌉₊:ℝ) ≤ 2*R := (Nat.ceil_lt_add_one hr0.le).le.trans (by linarith)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil _).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (show (2:ℝ)^(k+65) ≤ R by linarith) (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hr1 (by omega)
  have hdp := (manyPairQPrice q (σ.toRingHom.comp (algebraMap K F)).toRatAlgHom prec hr50 ht hv hd hc).1
  have hmass (τ : K →ₐ[ℚ] ℂ) := (manyPairQPrice q τ prec hr50 ht hv hd hc).2
  have price (l : Fin n → ℕ) (hl : (∑ j, l j) ≤ J) :=
    run (Y:=Unit) (fun _ : Unit => q) (fun _ => v) σ J d hj
      (hdp.trans ht'.ge) (by rw [Fintype.card_unit]; exact one_le_pow₀ (by decide)) (fun _ => hd)
      (fun τ _ => (hmass τ).trans (Real.exp_le_exp.mpr ht'.ge)) (fun w _ => hx w)
      (fun _ => ()) (fun _ => l) (fun _ => hl)
  refine ⟨(price (fun _ => 0) (by simp)).1,?_⟩
  intro l hl
  exact ⟨(price l hl).2.1 (),by simpa only [Fintype.sum_unique] using (price l hl).2.2⟩

#print axioms manyPairAtlasPoly
end
end Q484.JointCrystal
