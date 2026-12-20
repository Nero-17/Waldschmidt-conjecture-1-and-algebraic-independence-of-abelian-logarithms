import Q484.QuantFull.MixedLeftIdeal
import Q484.MixedFull.TorusJet

namespace Q484.QuantTheta
open Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.FourierCut Q484.Arch Q484.Smooth
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 1400000
variable {d m J N : ℕ} {ρ B ε : ℝ}

def sourceModeLinear (w : BoundedFrequency d m) : (Fin d → ℂ) →L[ℂ] ℂ :=
  ∑ j, ((2 * (Real.pi : ℂ) * Complex.I) * (-(w.val j : ℂ))) •
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)

theorem sourceModeLinear_apply (w : BoundedFrequency d m) (x : Fin d → ℂ) :
    sourceModeLinear w x =
      ∑ j, (2 * (Real.pi : ℂ) * Complex.I) * (-(w.val j : ℂ)) * x j := by
  simp [sourceModeLinear]

theorem sourceModeJet {A : Type} [Fintype A] [DecidableEq A] [NeZero N]
    (e : Fin d ≃ Letter A) (M : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : FullGrid A N) (k : Fin d → ℕ) :
    holoMultiDeriv (symbolDirections M) k (fun x => Complex.exp (sourceModeLinear w x))
      (fun i => (gridPoint (fullGridEquiv A N y ∘ e) i : ℂ)) /
        (∏ i, ((k i).factorial : ℂ)) = mixedMode e M w y k := by
  have h (i : Fin d) : sourceModeLinear w (symbolDirections M i) =
      (M *ᵥ (fun j => -(w.val j : ℂ))) i := by
    have h' := congrFun (symbolDirections_mulVec M (-w.val)) i
    rw [complexSymbol_axisFrequency, Finset.mul_sum] at h'
    simp only [Pi.neg_apply, Int.cast_neg] at h'
    rw [← h', sourceModeLinear_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have he (x : Fin d → ℝ) : Complex.exp (sourceModeLinear w (fun i => (x i : ℂ))) =
      realPhase x (-w.val) := by
    rw [realPhase_eq_exp, phaseZ, sourceModeLinear_apply]
    congr 1
    simp only [Pi.neg_apply]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hf : (fun x => Complex.exp (sourceModeLinear w x)) =
      (fun x => 1 * Complex.exp (sourceModeLinear w x)) := by simp
  rw [hf, holoMultiDeriv, torusWordDeriv]
  simp only [List.map_flatten, List.prod_flatten,
    List.map_ofFn, Function.comp_def, List.prod_ofFn, List.map_replicate,
    List.prod_replicate, one_mul, h, he, mixedMode, Finset.prod_div_distrib]
  ring

private theorem sourceApproxWord (v : Fin d → Fin d → ℂ) (l : List (Fin d))
    (f g : (Fin d → ℂ) → ℂ) (x : Fin d → ℂ)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖v i‖ ≤ ρ*B)
    (ha : ∀ z ∈ Metric.closedBall x ρ, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z)
    (he : ∀ z ∈ Metric.closedBall x ρ, ‖f z - g z‖ ≤ ε)
    (p : Fin d → ℂ) (hp : dist p x + (l.length:ℝ) * (ρ / J) ≤ ρ) (hJ : 0 < J) :
    ‖holoWordDeriv v l f p - holoWordDeriv v l g p‖ ≤ ε * B^l.length := by
  induction l generalizing p with
  | nil => simpa [holoWordDeriv] using he p (by simpa [Metric.mem_closedBall] using hp)
  | cons i l ih =>
    have hpos : 0 < B := by linarith
    have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hp
    have hm (t : ℂ) (ht : ‖t‖ ≤ B⁻¹) :
        dist (p + t • v i) x + (l.length:ℝ) * (ρ / J) ≤ ρ := by
      have hs : ‖t • v i‖ ≤ ρ / J := by
        rw [norm_smul]
        refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
        rw [inv_mul_le_iff₀ hpos, ← mul_div_assoc, le_div_iff₀ hj]
        nlinarith [hv i]
      have hd := dist_triangle (p + t • v i) p x
      rw [dist_eq_norm (p + t • v i) p, add_sub_cancel_left] at hd
      linarith
    have hmem (t : ℂ) (ht : ‖t‖ ≤ B⁻¹) : p + t • v i ∈ Metric.closedBall x ρ := by
      rw [Metric.mem_closedBall]
      exact le_trans (le_add_of_nonneg_right (by positivity)) (hm t ht)
    have hpx : p ∈ Metric.closedBall x ρ := by simpa using hmem 0 (by simp [hpos.le])
    let u := fun t : ℂ => p + t • v i
    let H := fun t => holoWordDeriv v l f (u t) - holoWordDeriv v l g (u t)
    have hd : DifferentiableOn ℂ H (Metric.closedBall 0 B⁻¹) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      obtain ⟨hf,hg⟩ := ha _ (hmem t ht)
      have hu : DifferentiableAt ℂ u t := by unfold u; fun_prop
      exact (((analyticAt_holoWordDeriv v l hf).differentiableAt.comp t hu).sub
        ((analyticAt_holoWordDeriv v l hg).differentiableAt.comp t hu)).differentiableWithinAt
    have hu : HasDerivAt u (v i) 0 := by
      simpa [u] using (((hasDerivAt_id' (0 : ℂ)).smul_const (v i)).const_add p)
    obtain ⟨hf,hg⟩ := ha p hpx
    have hf' := (analyticAt_holoWordDeriv v l hf).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hu (by simp [u])
    have hg' := (analyticAt_holoWordDeriv v l hg).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hu (by simp [u])
    have eq : deriv H 0 = holoWordDeriv v (i :: l) f p - holoWordDeriv v (i :: l) g p :=
      (hf'.sub hg').deriv
    rw [← eq, List.length_cons, pow_succ, ← mul_assoc, ← div_inv_eq_mul]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (inv_pos.mpr hpos) (hd.diffContOnCl_ball (Set.Subset.rfl))
    intro t ht
    rw [Metric.mem_sphere, dist_zero_right] at ht
    exact ih _ (hm t ht.le)

theorem sourceApproxJet (v : Fin d → Fin d → ℂ) (k : Fin d → ℕ)
    (f g : (Fin d → ℂ) → ℂ) (x : Fin d → ℂ)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖v i‖ ≤ ρ*B)
    (ha : ∀ z ∈ Metric.closedBall x ρ, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z)
    (he : ∀ z ∈ Metric.closedBall x ρ, ‖f z - g z‖ ≤ ε)
    (hk : (∑ i, k i) < J) :
    ‖holoMultiDeriv v k f x / (∏ i, ((k i).factorial : ℂ)) -
      holoMultiDeriv v k g x / (∏ i, ((k i).factorial : ℂ))‖ ≤ ε * B^J := by
  let l := (List.ofFn fun i : Fin d => List.replicate (k i) i).flatten
  have hl : l.length < J := by
    simpa [l, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn] using hk
  have hJ : 0 < J := Nat.zero_lt_of_lt hl
  have hp : dist x x + (l.length:ℝ) * (ρ / J) ≤ ρ := by
    rw [dist_self, zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le) hρ.le
  have hfac : 1 ≤ ‖∏ i, ((k i).factorial : ℂ)‖ := by
    rw [← Nat.cast_prod, Complex.norm_natCast]
    exact_mod_cast (show 1 ≤ ∏ i, (k i).factorial from Finset.prod_pos (fun i _ => Nat.factorial_pos _))
  rw [← sub_div, norm_div]
  refine (div_le_self (norm_nonneg _) hfac).trans ?_
  exact (sourceApproxWord v l f g x hρ hB hv ha he x hp hJ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hl.le)
      ((norm_nonneg _).trans (he x (Metric.mem_closedBall_self hρ.le))))

end
end Q484.QuantTheta
