import Q484.HeightFull.OrbitWordMoving
import Q484.SignedFull.ScaledSampling
import Q484.QuantFull.DistanceBoth
import Q484.Tensor.Tests

namespace Q484.Height
open Q484.Main Q484.QuantTheta Q484.MovingCompare Q484.Stopping Q484.Tensor Q484.Readout
open Q484.Crystal Q484.Upper Q484.Scales Q484.Signed Filter
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

private theorem orbitSmallBasis {κ : Type} [Fintype κ] {b n t j : ℕ} (hb : 0 < b)
    (hn : n = Fintype.card κ) (ht : n.factorial*n+n+1 ≤ t)
    (F : Set (κ → ℤ)) (hF : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^prevBits b t j)
    (hpos : 0 < Module.finrank ℤ (integralSolutions F)) :
    ∃ w, 0 < w ∧ w ≤ n ∧ ∃ B : Module.Basis (Fin w) ℤ (rationalLattice (equationSpace ℚ F)),
      ∀ i, ‖(B i).val‖ ≤ (2:ℝ)^count b t j := by
  rw [rationalLattice_equations]
  obtain ⟨u,w,hu,B,hB⟩ := saturatedBasis F _ _ (integralSolutions_iff F) hF
  rw [Module.finrank_eq_card_basis B,Fintype.card_fin] at hpos
  have he := hu.trans hn.symm
  refine ⟨w,hpos,by omega,B,?_⟩
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro z
  rw [Int.norm_eq_abs]
  have hh := height_bound (j := j) hb ht he
  have hv : |(B i).val z| ≤ (2:ℤ)^count b t j := (hB i z).trans (by exact_mod_cast hh)
  exact_mod_cast hv

private theorem orbitSmallCost {w n d k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hnd : n = d^k) (hw : w ≤ n) {θ η D B : ℝ} (ht : θ < 1) (hη : η ≤ 1/2)
    (hD : 1 ≤ D) (hB : 1 ≤ B) (hmax : B ^ n ≤ D ^ ((1:ℝ)/4))
    (x : Fin w → ℝ) (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ B) :
    D ^ (η + (1+θ) * exponent d k * k * w) * ∏ i, x i ≤ D := by
  have hp : ∏ i, x i ≤ D ^ ((1:ℝ)/4) := by
    refine le_trans (Finset.prod_le_prod₀ (g := fun _ => B) (fun i _ => hx i)
      (fun i _ => hu i)) ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (pow_le_pow_right₀ hB hw).trans hmax
  refine (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by linarith : 0 ≤ D) _)).trans ?_
  rw [← Real.rpow_add (by linarith : 0 < D)]
  refine (Real.rpow_le_rpow_of_exponent_le hD (z := (1:ℝ)) ?_).trans_eq (Real.rpow_one _)
  have h := test_exponent_le hn hk hw
  rw [← show 1 / (100 * (n:ℝ) * k) = exponent d k by rw [hnd]; rfl]
  have hmul := mul_le_mul_of_nonneg_right (show 1+θ ≤ 2 by linarith)
    (show 0 ≤ 1 / (100 * (n:ℝ) * k) * k * w by positivity)
  linarith only [hη,h,hmul]

theorem orbitWordScale {r d b : ℕ} {j seq : ℕ → ℕ}
    (e : Fin d ≃ Col I J) (hr : 0 < r) (v : Col I J → ℂ) (hv : v .scalar ≠ 0)
    (hb : 0 < b)
    (stop : ∀ᶠ t in atTop, markStopped r (Fintype.card (MarkWord I J (2*r))) v
      (cutoff b t) (level b (Fintype.card (MarkWord I J (2*r))) t) (j t))
    (scale : PaperScale seq (fun t => degree b t (j t)))
    {θ η : ℝ} (ht : θ < 1) (hη : η ≤ 1/2) :
    ∀ᶠ t in atTop,
      let n := Fintype.card (MarkWord I J (2*r))
      let F := stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) v)
        (cutoff b t) (stageError n (level b n t)) (j t)
      let D := (degree b t (j t) : ℝ)
      seq t ≤ 2 * stageSize n (level b n t) (j t) →
      ∃ w, 0 < w ∧ ∃ basis : Module.Basis (Fin w) ℤ (rationalLattice (equationSpace ℚ F)),
        D ^ (η + (1+θ) * exponent d (2*r) * (2*r:ℕ) * w) * (∏ i, ‖(basis i).val‖) ≤ D ∧
        ∃ ε : ℝ, Metric.infDist (pureCoordinates (2*r) v) (equationSpace ℂ F : Set _) ≤ ε ∧
          Real.sqrt (Fintype.card (Fin (2*r) → Fin d) : ℝ) * ε ≤
          (2 : ℝ) ^ (-2 * ((seq t : ℝ) * D ^ ((1+θ) * exponent d (2*r)))) := by
  let n := Fintype.card (MarkWord I J (2*r))
  have hnd : n = d^(2*r) := by
    rw [show n = Fintype.card (Fin (2*r) → Fin d) from
      (Fintype.card_congr (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e)).symm,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have hj : ∀ᶠ t in atTop, j t < n := stop.mono fun _ hs => hs.1
  have lim := exp_little (F := fun t => (2:ℝ)^count b t (j t))
    (G := fun t => (degree b t (j t):ℝ)) (Eventually.of_forall fun t => by positivity)
    (tendsto_natCast_atTop_atTop.comp scale.D_top) (height_littleO hb hj)
    (n:ℝ) (by norm_num : 0 < (1:ℝ)/4)
  have top := level_top b n
  filter_upwards [hj,scaled_marked_rank r n rfl v hv hb stop,
    eventually_ge_atTop (n.factorial*n+n+1), top.eventually (eventually_ge_atTop 16),
    top.eventually (eventually_ge_atTop n),top.eventually (eventually_ge_atTop (n*n.factorial)),
    scale.D_top.eventually (eventually_ge_atTop 1),lim.bound one_pos,
    distanceBoth scale d (2*r) ht (Real.sqrt (Fintype.card (Fin (2*r) → Fin d) : ℝ)) 0]
    with t hjt rank ht₀ h16 hnd₀ hnf hD hlim herr
  intro n' F D hm
  have ht1 : 1 ≤ t := by omega
  have hcoef := pure_stage_hb (2*r) v (cutoff b t) (stageError n (level b n t)) (j t)
    (2^prevBits b t (j t)) (one_le_pow₀ (by decide)) (fun _ hi => previous_cutoff hb ht1 hi)
  obtain ⟨w,hw,hwn,basis,hbasis⟩ := orbitSmallBasis hb rfl ht₀ F hcoef rank.1
  refine ⟨w,hw,basis,?_,((2:ℝ)^((seq t)^4))⁻¹,?_,herr.1⟩
  · have hmax : ((2:ℝ)^count b t (j t))^n ≤ D^((1:ℝ)/4) := by
      simp only [Real.rpow_natCast,one_mul,Real.norm_eq_abs] at hlim
      exact (le_abs_self _).trans (hlim.trans_eq (abs_of_nonneg (by positivity)))
    exact orbitSmallCost (show 0 < n by omega) (by omega) hnd hwn ht hη
      (show 1 ≤ D by unfold D; exact_mod_cast hD) (one_le_pow₀ (by norm_num)) hmax
      (fun i => ‖(basis i).val‖) (fun _ => norm_nonneg _) hbasis
  · let l := level b n t
    let m := stageSize n l (j t)
    have hl : 1 ≤ l := (by decide : 1 ≤ 16).trans h16
    have hge : l ≤ m := stageSize_ge n l (j t) hl
    have hR := Nat.pow_le_pow_right (n := 2) (by decide) hge
    have budget := stage_budget n (2^l) m (hnd₀.trans hge) ((by decide : 4 ≤ 16).trans (h16.trans hge))
      ((hnf.trans (Nat.lt_two_pow_self (n := l)).le).trans hR) hR
    obtain ⟨z,hz,err⟩ := pure_stage_distance (2*r) v (cutoff b t) (stageError n l) (j t)
      (2^l) (((2:ℝ)^(m^10))⁻¹) (one_le_pow₀ (by decide)) (by
        intro i hi
        simpa [l] using cutoff_le hb ht1 (hi.trans hjt).le) (by positivity) (by
        intro i hi
        apply inv_anti₀ (by positivity)
        apply pow_le_pow_right₀ (by norm_num)
        exact Nat.pow_le_pow_left (stageSize_anti n l hl (Nat.succ_le_of_lt hi)) _)
    refine (Metric.infDist_le_dist_of_mem (show z ∈ (equationSpace ℂ F : Set _) from hz)).trans ?_
    rw [dist_eq_norm]
    refine (err.trans budget).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_))
    calc
      _ ≤ (2*m)^4 := Nat.pow_le_pow_left hm _
      _ = 16 * m^4 := by ring
      _ ≤ m * m^4 := Nat.mul_le_mul_right _ (h16.trans hge)
      _ = m^5 := by ring

#print axioms orbitWordScale
end Q484.Height

