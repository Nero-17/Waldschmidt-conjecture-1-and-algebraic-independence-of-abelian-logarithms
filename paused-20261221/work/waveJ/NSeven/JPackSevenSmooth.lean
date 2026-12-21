import JPackSevenBoundedProduct
import JPackSevenLeibniz
open MeasureTheory
namespace Q484.PackSeven

theorem smooth_product_decay {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (n : ℤ) (hn : n ≠ 0) (q : ℕ) (A B : ℝ) (f g : Ω → ℝ → ℂ) (χ : Ω → ℂ)
    (hχ : ∀ ω, ‖χ ω‖ = 1) (hχc : Continuous χ)
    (hf : ∀ ω, ContDiff ℝ q (f ω)) (hg : ∀ ω, ContDiff ℝ q (g ω))
    (hp : ∀ ω, Function.Periodic (f ω * g ω) 1)
    (hjoint : Continuous (fun p : Ω × ℝ => f p.1 p.2 * g p.1 p.2))
    (hfj : ∀ ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q, ‖iteratedDeriv k (f ω) x‖ ≤ A * B^k)
    (hgj : ∀ ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q, ‖iteratedDeriv k (g ω) x‖ ≤ B^k) :
    ‖∫ p : Ω × ℝ, (f p.1 p.2 * g p.1 p.2 * phase n p.2) * χ p.1
        ∂(ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))‖ ≤
      A * min 1 (((B+B)/‖frequency n‖)^q) := by
  have hfg (ω : Ω) : ContDiff ℝ q (f ω * g ω) := (hf ω).mul (hg ω)
  have hper (ω : Ω) (k : ℕ) : Function.Periodic (iteratedDeriv k (f ω * g ω)) 1 := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hp ω
    | succ k ih =>
      rw [iteratedDeriv_succ]
      intro x
      have he : (fun y : ℝ => iteratedDeriv k (f ω * g ω) (y + 1)) =
          iteratedDeriv k (f ω * g ω) := funext ih
      have hd := congrArg (fun G : ℝ → ℂ => deriv G x) he
      change deriv (fun y : ℝ => iteratedDeriv k (f ω * g ω) (y + 1)) x =
          deriv (iteratedDeriv k (f ω * g ω)) x at hd
      rw [deriv_comp_add_const] at hd
      exact hd
  have h := bounded_product_decay ν n hn q A (B+B)
    (fun ω k => iteratedDeriv k (f ω * g ω)) χ hχ hχc
    (by
      intro ω k hk x _
      rw [iteratedDeriv_succ]
      have hd : Differentiable ℝ (iteratedDeriv k (f ω * g ω)) :=
        (hfg ω).differentiable_iteratedDeriv k (by exact_mod_cast hk)
      exact (hd x).hasDerivAt)
    (by
      intro ω k hk
      exact ((hfg ω).continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn)
    (by intro ω k _; simpa only [zero_add] using hper ω k 0)
    (by simpa only [iteratedDeriv_zero, Pi.mul_apply] using hjoint)
    (fun ω x hx => actual_deriv_leibniz q (f ω) (g ω) x A B (hf ω) (hg ω)
      (hfj ω x hx) (hgj ω x hx))
    (by
      intro ω x hx
      have h0 := actual_deriv_leibniz 0 (f ω) (g ω) x A B
        ((hf ω).of_le (by simp)) ((hg ω).of_le (by simp))
        (fun k hk => hfj ω x hx k (hk.trans (Nat.zero_le _)))
        (fun k hk => hgj ω x hx k (hk.trans (Nat.zero_le _)))
      simpa using h0)
  simpa only [iteratedDeriv_zero, Pi.mul_apply] using h

end Q484.PackSeven

