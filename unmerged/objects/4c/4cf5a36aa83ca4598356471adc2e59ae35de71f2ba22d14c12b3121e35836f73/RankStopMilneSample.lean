import Q484.HeightFull.RankStopCoprime
import Q484.Scales.Paper

namespace Q484.Height
open Q484.Main Q484.Signed Q484.Scales Filter

theorem rankStopMilneSample {κ : Type} [Fintype κ] [DecidableEq κ] {base : κ} {h : κ → ℂ}
    {b n₀ p k₁ : ℕ} [hp : Fact p.Prime] {N seq j q deg : ℕ → ℕ} {forms : ℕ → Set (κ → ℤ)}
    (hb : 0 < b) (hn : 0 < n₀) (growth : Tendsto N atTop atTop)
    (sample : ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (scaledPool b j t) (q t) ∧
      ConditionedAt base h (forms t) (scaledPool b j t) p k₁ (N t) (q t))
    (scale : PaperScale seq deg) :
    ∀ᶠ t in atTop, ¬p ∣ seq t ^ k₁ ∧ n₀.Coprime (seq t ^ k₁) ∧
      Nonempty (Fin ⌈(X (seq t))^3⌉₊) := by
  filter_upwards [rankStopCoprime hb hn growth sample,rankStopCoprime hb hp.out.pos growth sample,
    scale.m_top.eventually (eventually_gt_atTop 1)] with t hc hp' ht
  have hx : 0 < X (seq t) :=
    div_pos (Real.log_pos (by exact_mod_cast ht : (1 : ℝ) < (seq t : ℝ)))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact ⟨hp.out.coprime_iff_not_dvd.mp hp',hc,⟨⟨0,Nat.ceil_pos.mpr (pow_pos hx 3)⟩⟩⟩

#print axioms rankStopMilneSample
end Q484.Height
