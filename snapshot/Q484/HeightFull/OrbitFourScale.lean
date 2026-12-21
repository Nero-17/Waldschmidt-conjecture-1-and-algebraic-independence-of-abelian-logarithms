import Q484.CompareFull.Four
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

private theorem orbitFourBasis {κ : Type} [Fintype κ] {b n t j : ℕ} (hb : 0 < b)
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

open Q484.CompareFull
theorem orbitFourScale {r d b : ℕ} {j seq : ℕ → ℕ}
    (e : Fin d ≃ Col I J) (hr : 0 < r) (v : Col I J → ℂ) (hv : v .scalar ≠ 0)
    (hb : 0 < b)
    (stop : ∀ᶠ t in atTop, markStopped r (Fintype.card (MarkWord I J (2*r))) v
      (cutoff b t) (level b (Fintype.card (MarkWord I J (2*r))) t) (j t))
    (scale : PaperScale seq (fun t => degree b t (j t))) :
    ∀ᶠ t in atTop,
      let n := Fintype.card (MarkWord I J (2*r))
      let F := stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) v)
        (cutoff b t) (stageError n (level b n t)) (j t)
      let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
      seq t ≤ 2 * stageSize n (level b n t) (j t) →
      ∀ (S : AddSubgroup (MarkWord I J (2*r) → ZMod ((seq t)^(2*r))))
        (A : CoordinateAut (Col I J) ((seq t)^(2*r))),
        FrequencyBudget (S.map (orderedTensor _ _ (2*r) A).toAddEquiv.toAddMonoidHom)
          ((integralSolutions F).toAddSubgroup.map (reduceIntegral ((seq t)^(2*r)))) (degree b t (j t)) →
        Four (relabelGroup (orbitGridUnit e A) (S.map (permute idx ((seq t)^(2*r))).toAddMonoidHom))
          (degree b t (j t):ℝ) ((2:ℝ)^count b t (j t)) (seq t) (fun a => ∏ i, v (e (a i))) := by
  let n := Fintype.card (MarkWord I J (2*r))
  have hj : ∀ᶠ t in atTop, j t < n := stop.mono fun _ hs => hs.1
  have top := level_top b n
  filter_upwards [hj,scaled_marked_rank r n rfl v hv hb stop,
    eventually_ge_atTop (n.factorial*n+n+1), top.eventually (eventually_ge_atTop 17),
    top.eventually (eventually_ge_atTop n),top.eventually (eventually_ge_atTop (n*n.factorial))]
    with t hjt rank ht₀ h16 hnd₀ hnf
  intro n' F idx hm S A hfreq
  have ht1 : 1 ≤ t := by omega
  have hcoef := pure_stage_hb (2*r) v (cutoff b t) (stageError n (level b n t)) (j t)
    (2^prevBits b t (j t)) (one_le_pow₀ (by decide)) (fun _ hi => previous_cutoff hb ht1 hi)
  obtain ⟨w,hw,_,basis,hbasis⟩ := orbitFourBasis hb rfl ht₀ F hcoef rank.1
  refine ⟨pull idx (equationSpace ℚ F),w,hw,basis.map (latticeEquiv idx (equationSpace ℚ F)),?_,?_,?_⟩
  · intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro u
    exact (norm_le_pi_norm (basis i).val (idx u)).trans (hbasis i)
  · rw [orbitGridRelabel,permutedIndex]
    have hi := hfreq.1
    rw [← rationalLattice_equations F] at hi
    exact Nat.cast_le.mpr hi
  · let l := level b n t
    let m := stageSize n l (j t)
    have hl : 1 ≤ l := (by decide : 1 ≤ 17).trans h16
    have hge : l ≤ m := stageSize_ge n l (j t) hl
    have hR := Nat.pow_le_pow_right (n := 2) (by decide) hge
    have budget := stage_budget n (2^l) m (hnd₀.trans hge) ((by decide : 4 ≤ 17).trans (h16.trans hge))
      ((hnf.trans (Nat.lt_two_pow_self (n := l)).le).trans hR) hR
    obtain ⟨z,hz,err⟩ := pure_stage_distance (2*r) v (cutoff b t) (stageError n l) (j t)
      (2^l) (((2:ℝ)^(m^10))⁻¹) (one_le_pow₀ (by decide)) (by
        intro i hi
        simpa [l] using cutoff_le hb ht1 (hi.trans hjt).le) (by positivity) (by
        intro i hi
        apply inv_anti₀ (by positivity)
        apply pow_le_pow_right₀ (by norm_num)
        exact Nat.pow_le_pow_left (stageSize_anti n l hl (Nat.succ_le_of_lt hi)) _)
    have dist : Metric.infDist (pureCoordinates (2*r) v) (equationSpace ℂ F : Set _) ≤
        ((2:ℝ)^(m^5))⁻¹ := by
      refine (Metric.infDist_le_dist_of_mem (show z ∈ (equationSpace ℂ F : Set _) from hz)).trans ?_
      rw [dist_eq_norm]
      exact err.trans budget
    refine (permuteDist idx F dist).trans ?_
    rw [show Fintype.card (Fin (2*r) → Fin d) = n from Fintype.card_congr idx]
    have hnm := hnd₀.trans hge
    have hsm : Real.sqrt (n:ℝ) ≤ (2:ℝ)^m := by
      refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
      have hpow := (Nat.lt_two_pow_self (n:=m)).le
      exact le_trans (by exact_mod_cast hnm.trans hpow : (n:ℝ) ≤ (2:ℝ)^m)
        (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
    rw [Real.rpow_neg (by norm_num), ← Nat.cast_pow,Real.rpow_natCast]
    apply (mul_le_mul_of_nonneg_right hsm (by positivity)).trans
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hm4 : m ≤ m^4 := le_self_pow₀ (by omega) (by decide)
    calc
      _ ≤ m^4 + (2*m)^4 := Nat.add_le_add hm4 (Nat.pow_le_pow_left hm _)
      _ = 17 * m^4 := by ring
      _ ≤ m * m^4 := Nat.mul_le_mul_right _ (h16.trans hge)
      _ = m^5 := by ring

#print axioms orbitFourScale
end Q484.Height
