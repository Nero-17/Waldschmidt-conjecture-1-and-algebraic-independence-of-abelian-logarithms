import Q484.QuantFull.OrbitMoving
import Q484.QuantFull.LayerClose
import Q484.Quant.Stage

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open Q484.Upper Q484.Mixed Q484.Tensor
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 4000000 in
theorem QuantitativeInput.SmallValue.orbitClose {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : Fin d ≃ Letter ι)
    {A C : ℝ} {b : ℕ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hb : 1 ≤ b) (hC : ScaleBound b u C)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
    {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u) :
    let k := Fintype.card ι * r
    let a := exponent d k
    ∀ {β L : ℝ}, 0 < β → β < 1 → 0 < L → L * β < a →
    (∀ w : ℕ, w ≤ u-j → a*((1+x.θ)*(k:ℝ))*w < L) →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (stageD β L (x.powerStage A n j)))
      atTop (nhds 0) →
    ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n in atTop, stage n = j →
      let y := x.powerStage A n
      let D := stageD β L (y j)
      let F := powerForms k τ U v C (y (u-1)) y j
      let N := m n ^ k
      ∀ {Γ : Type} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N))
        (g : Γ → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (γ : Γ)
        (M : (Letter ι → ZMod N) ≃ₗ[ZMod N] (Letter ι → ZMod N)),
        g γ = reindexUnit e M →
        FrequencyBudget
          (S.map (orderedTensor (ZMod N) (Letter ι) k M).toAddEquiv.toAddMonoidHom)
          ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) (⌈y j⌉₊ ^ groupCount β (y j)) →
        Q484.QuantTheta.moving x.θ (m := m n) (S.map (permute (wordEquiv k e) N).toAddMonoidHom)
          g (periodVector τ U v ∘ e) (⌈D⌉₊:ℝ) η γ := by
  intro k a β L hβ hβ' hL hLβ hgap hrow
  obtain ⟨η,hη,h⟩ := hs.layerCloseFixed hr hd (wordEquiv k e) hA hsize hb hC hτ hu stop j hj
    hβ hβ' hL hgap hrow
  refine ⟨η,hη,?_⟩
  obtain ⟨hp,_⟩ := hs.receiver hr hA hb hC hβ hβ' hL stop.range
  have hy := x.powerStage_tendsto (zero_lt_one.trans_le hA) hj
  filter_upwards [h 0 1,(smooth_top.comp hp.m_top).eventually (eventually_ge_atTop 2),
    hy.eventually (stage_fraction hβ hL (show (0:ℝ) < 1 by norm_num) hLβ 1),
    hy.eventually (eventually_ge_atTop 0)] with n hn hr₂ hf hy₀
  intro hjn y D F N Γ S g γ M hg hfreq
  have hthreshold : D^L ≤ ((⌈y j⌉₊ ^ groupCount β (y j) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact hf.2.2.le.trans (pow_le_pow_left₀ hy₀ (Nat.le_ceil _) _)
  refine orbitMovingClose e τ U v F S g γ M hg hthreshold hfreq
    (fun T => (hn hjn T).1) ?_
  rw [Real.rpow_one, neg_mul, mul_comm 2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (mul_le_mul_of_nonneg_left hr₂ (by positivity)))

#print axioms QuantitativeInput.SmallValue.orbitClose
end Q484.Quant
