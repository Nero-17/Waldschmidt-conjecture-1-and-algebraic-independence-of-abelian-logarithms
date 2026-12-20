import Q484.HeightFull.ChosenSignedFourOmega
import Q484.HeightFull.Rank61SingleSelect
import Q484.Criterion.SectionSpan
import Q484.QuantFull.PermuteDist
namespace Q484.QuantTheta
open Q484.MovingCompare Q484.Stopping Q484.Main Q484.Readout Q484.Criterion
open scoped Classical

variable {J σ : Type} [Fintype J] [Fintype σ] {k : ℕ}

theorem selectedRationalDistance24 (e : J → (Fin k → σ))
    (F : Set ((Fin k → σ) → ℤ)) (c : (Fin k → σ) → ℚ)
    (V : Submodule ℚ (J → ℚ)) (hp : ∀ w ∈ equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c), w ∘ e ∈ V)
    {x v : (Fin k → σ) → ℂ} {m : ℕ} (hm : 0 < m)
    (a : ℂ) (hcard : Real.sqrt (Fintype.card J : ℝ) * ‖a‖ ≤ (m:ℝ))
    (hv : v ∈ equationSpace ℂ F) (hc : continuousRationalFunctional ℂ c v = 0)
    (hx : ‖x-v‖ ≤ ((2:ℝ)^(m^4))⁻¹ / (m:ℝ)) :
    Metric.infDist (WithLp.toLp 2 ((a • x) ∘ e) : EuclideanSpace ℂ J)
      (complexSpace V : Set _) ≤
        (2:ℝ)^(-((m:ℝ)^4)) := by
  have hz : v ∈ equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap :=
    ⟨hv,hc⟩
  have hmem : WithLp.toLp 2 (v ∘ e) ∈
      complexSpace V := by
    clear hx hv hc
    rw [rational_section_complexify] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have hm := hp w hw
      exact Submodule.subset_span ⟨⟨w ∘ e, hm⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  have hscaled : WithLp.toLp 2 ((a • v) ∘ e) ∈
      complexSpace V :=
    Submodule.smul_mem _ a hmem
  refine (Metric.infDist_le_dist_of_mem hscaled).trans ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine le_trans ?_ (show Real.sqrt (Fintype.card J : ℝ) * ‖a • x - a • v‖ ≤ (2:ℝ)^(-((m:ℝ)^4)) from ?_)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    change ∑ i : J, ‖(a • x - a • v) (e i)‖ ^ 2 ≤ _
    calc
      _ ≤ ∑ _i : J, ‖a • x - a • v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (a • x - a • v) (e i)) _
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  · rw [Real.rpow_neg (by norm_num), ← Nat.cast_pow, Real.rpow_natCast]
    rw [← smul_sub,norm_smul,← mul_assoc,mul_comm _ ‖x-v‖]
    exact (mul_le_mul_of_nonneg_left hcard (norm_nonneg _)).trans ((le_div_iff₀ (by positivity : 0 < (m:ℝ))).mp hx)

#print axioms selectedRationalDistance24
end Q484.QuantTheta

open Q484.Signed Q484.NodeVary
open Matrix Q484.Smooth Q484.Tensor Q484.CompareFull Q484.Upper Q484.Scales
open Q484.QuantTheta Q484.MovingCompare
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
theorem stage_selected_distance24 (ω : ℂ)
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) {T : Type} [Fintype T] (idx : T → (Fin (2*r) → Col I J))
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c) :
    ∀ᶠ l : ℕ in atTop, ∀ (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ),
      (∀ i < j, H i ≤ ((2^(l^4) : ℕ) : ℤ) ∧ ε i ≤ ((2:ℝ)^(2*l^5))⁻¹) →
      let W := markedStage r (markNormalized fst snd e n U v z 0 0) H ε j
      (∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W) →
      ∀ k : ℕ, l ≤ k → k ≤ 2*l → ∀ L : ℕ, L ≤ k^D →
      W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
      ∀ (F : Set ((Fin (2*r) → Col I J) → ℤ)), W = equationSpace ℂ F →
      ∀ (V : Submodule ℚ (T → ℚ)), (∀ w ∈ equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c), w ∘ idx ∈ V) →
      ∀ i : MarkParam I J → Fin L, ∀ direction : T → ℂ,
        U.det^(2*r) • direction = gridTensor fst snd r U p a (some i) ∘ idx →
        Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • direction) : EuclideanSpace ℂ T)
          (complexSpace V : Set _) ≤
          (2:ℝ)^(-((k:ℝ)^4)) := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (Real.sqrt (Fintype.card T : ℝ) * ‖ω^(2*r) * (U.det^(2*r))⁻¹‖)
  filter_upwards [stage_near_signed r fst snd e n U v z hn hU p a Φ ha read D,
    eventually_ge_atTop (n₀+1)] with l near hl
  intro H ε j prev W stable k hlk hk L hL
  obtain ⟨hlt,y,hy,hy₀,dist⟩ := near H ε j prev stable k hlk hk L hL
  refine ⟨hlt,?_⟩
  intro F hF V hp i direction heq
  have he : direction = ((U.det^(2*r))⁻¹ • gridTensor fst snd r U p a (some i)) ∘ idx := by
    change direction = (U.det^(2*r))⁻¹ • (gridTensor fst snd r U p a (some i) ∘ idx)
    rw [← heq,inv_smul_smul₀ (pow_ne_zero _ hU)]
  have heω : (ω^(2*r)) • direction = ((ω^(2*r) * (U.det^(2*r))⁻¹) • gridTensor fst snd r U p a (some i)) ∘ idx := by
    rw [he,mul_smul]; rfl
  rw [heω]
  refine selectedRationalDistance24 idx F c V hp (by omega : 0 < k) _ ?_ ?_ ?_ (dist i)
  · exact hn₀.le.trans (by exact_mod_cast (show n₀ ≤ k by omega))
  · rw [← hF]
    exact hy i
  · rw [← hc]
    exact hy₀ i


theorem selected_grid_tensor24 {d L r : ℕ} (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (p : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I J → Fin L) :
    U.det^(2*r) • (fun u : Fin (2*r) → Fin d =>
      tensorAction (2*r) (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)
        (fun w => σ (eval (fun i => gridNode K (x i)) (coefficients row col r p a K w)))
        (selectCol ∘ e ∘ u)) =
      gridTensor row col r U p a (some x) ∘ (fun u => selectCol ∘ e ∘ u) := by
  let ix := (Fintype.equivFin (Col I J)).symm
  let h := fun w => σ (eval (fun i => gridNode K (x i)) (coefficients row col r p a K w))
  have he := chosenGridDirection ix row col r p a σ U n hn Ω hτ hU x
  have ht := globalFullTransform_tensor (k:=2*r) ix
    (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ) h
  change U.det^(2*r) • globalFullTransform (fun _ : Fin (2*r) =>
    ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix ix ix)ᵀ)
    (fun j => h (ix ∘ j)) = _ at he
  rw [ht] at he
  funext u
  have hh := congrFun he (ix.symm ∘ (selectCol ∘ e ∘ u))
  have eq : ix ∘ (ix.symm ∘ (selectCol ∘ e ∘ u)) = selectCol ∘ e ∘ u := by
    funext i
    simp
  simp only [Pi.smul_apply,eq] at hh
  exact hh

#print axioms stage_selected_distance24
#print axioms selected_grid_tensor24
end Q484.HeightGrid
