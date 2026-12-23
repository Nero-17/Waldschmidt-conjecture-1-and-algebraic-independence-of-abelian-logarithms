import N50_Slack
import Q484Recovery119
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
namespace Q484.Spectral
open Real Filter Topology

theorem n50_entropy_cont : Continuous patternEntropy := by
  have h : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  exact (((Real.continuous_mul_log.comp h).neg.sub Real.continuous_mul_log).div_const
    (Real.log 2)).add continuous_id

theorem n50_entropy_mono : MonotoneOn patternEntropy (Set.Icc (0 : ℝ) (2/3)) := by
  intro x hx y hy hxy
  have h := n50_max119 x y ⟨hx.1,by linarith [hx.2]⟩ hxy
  rwa [min_eq_left hy.2] at h

theorem n50_entropy (ε : ℝ) (b q : ℕ)
    (hn : 0 ≤ log (1 + 3 * ε) / log 2 + (b : ℝ) / (b + (q : ℝ)))
    (hr : log (1 + 3 * ε) / log 2 + (b : ℝ) / (b + (q : ℝ)) ≤ 2/3) :
    let a := log (1 + 3 * ε) / log 2
    let c := (b : ℝ) / (b + (q : ℝ))
    ∃ l u : ℕ → ℝ, (∀ n, a < l n ∧ c < u n ∧ l n + u n < 1) ∧
      StrictAnti (fun n => l n + u n) ∧
      (∀ n, min (l n + u n) (2/3) ∈ Set.Icc (0:ℝ) (l n + u n) ∧
        ∀ x ∈ Set.Icc (0:ℝ) (l n + u n),
          patternEntropy x ≤ patternEntropy (min (l n + u n) (2/3))) ∧
      Tendsto (fun n => patternEntropy (min (l n + u n) (2/3))) atTop
        (𝓝 (patternEntropy (a+c))) := by
  intro a c
  change 0 ≤ a+c at hn
  change a+c ≤ 2/3 at hr
  obtain ⟨l,u,hu,hs,ht,_⟩ := n50_slack ε b q hr
  refine ⟨l,u,hu,hs,?_,?_⟩
  · intro n
    obtain ⟨hl,hc,h1⟩ := hu n
    have hp := hn.trans (add_le_add hl.le hc.le)
    refine ⟨⟨le_min hp (by norm_num),min_le_left _ _⟩,?_⟩
    intro x hx
    exact n50_max119 _ _ ⟨hx.1,hx.2.trans h1.le⟩ hx.2
  · have h := ht.min (tendsto_const_nhds (x := (2/3:ℝ)))
    rw [min_eq_left hr] at h
    exact (n50_entropy_cont.tendsto _).comp h
end Q484.Spectral
