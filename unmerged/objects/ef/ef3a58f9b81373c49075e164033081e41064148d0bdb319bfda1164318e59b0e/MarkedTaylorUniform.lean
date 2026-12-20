import Q484.HeightComplex.MarkedTaylorCoeff
import Q484.HeightComplex.MarkedTaylor
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
namespace Q484.Height.FW
open Filter Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem markedTaylorUniform (u : ℂ) (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.closedBall u (2*r))) (a : ℕ → ℂ)
    (ha : ∀ n, iteratedDeriv (n+1) f u / (↑(n+1).factorial : ℂ) = a n) :
    TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N,
      a n * (w-u)^(n+1)) (fun w => f w - f u) atTop (Metric.sphere u r) := by
  have hs : ∀ w ∈ Metric.sphere u r, HasSum (fun n : ℕ => a n * (w-u)^(n+1)) (f w - f u) := by
    intro w hw
    have hw' : w ∈ Metric.ball u (2*r) := by
      rw [mem_ball_iff_norm,mem_sphere_iff_norm.mp hw]; linarith
    have ht := Complex.hasSum_taylorSeries_on_ball (hd.mono Metric.ball_subset_closedBall) hw'
    have ht' := (hasSum_nat_add_iff' 1).mpr ht
    simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,
      iteratedDeriv_zero] at ht'
    refine ht'.congr_fun ?_
    intro n
    rw [← ha n,smul_eq_mul,smul_eq_mul]
    ring
  have hu : u + (r : ℂ) ∈ Metric.sphere u r := by
    rw [mem_sphere_iff_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hb := (hs _ hu).summable.norm
  have ht := tendstoUniformlyOn_tsum_nat (s := Metric.sphere u r)
    (f := fun n w => a n * (w-u)^(n+1)) hb (by
      intro n w hw
      simp only [norm_mul,norm_pow,mem_sphere_iff_norm.mp hw,mem_sphere_iff_norm.mp hu,le_refl])
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε he] with N hN
  intro w hw
  rw [← (hs w hw).tsum_eq]
  exact hN w hw

theorem laurentCircle_full (P : Periods) (S : Finset ℂ) (L : ℂ → ℂ) (r B : ℝ)
    (h : Hyp P S L r B) (u : ℂ) (hu : u ∈ S) (z : ℂ) (hz : away P S (4*r) z)
    (hd : DifferentiableOn ℂ (fun w => zeta P (z-w)) (Metric.closedBall u (2*r)))
    (hζ : ∀ᶠ w in 𝓝 u, HasDerivAt (fun w => zeta P (z-w)) (wp P (z-w)) w) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, negativeCoeff L r u (n+1) * poleTerm P u (n+1) z)
      atTop (𝓝 (laurentCircle P L r u z - negativeCoeff L r u 0 * zeta P (z-u))) :=
  laurentCircle_tendsto P S L r B h u hu z hz
    (markedTaylorUniform u r h.small.1 _ hd _ (markedTaylorCoeff P u z hζ))

theorem laurentCircle_classical
    (hd : Q484.HeightFull.MarkedArchClassical.classicalZetaDerivative)
    (P : Periods) (S : Finset ℂ) (L : ℂ → ℂ) (r B : ℝ)
    (h : Hyp P S L r B) (u : ℂ) (hu : u ∈ S) (z : ℂ) (hz : away P S (4*r) z) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, negativeCoeff L r u (n+1) * poleTerm P u (n+1) z)
      atTop (𝓝 (laurentCircle P L r u z - negativeCoeff L r u 0 * zeta P (z-u))) := by
  obtain ⟨hf,hζ⟩ := markedTaylorDisc hd P u z h.small.1 (hz u hu)
  exact laurentCircle_full P S L r B h u hu z hz hf hζ

#print axioms laurentCircle_classical
end
end Q484.Height.FW
