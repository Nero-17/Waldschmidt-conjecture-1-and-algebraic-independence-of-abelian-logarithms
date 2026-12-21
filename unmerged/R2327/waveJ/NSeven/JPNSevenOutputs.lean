import JMNSevenOutputs
import JLNSevenOutputs
open Filter Topology
namespace Q484.AddGauss
theorem n7_exp_from_normalized {L G V : Type*} [NontriviallyNormedField L]
    [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G]
    [NormedAddCommGroup V] [NormedSpace L V]
    (l : OpenPartialHomeomorph G V) (hl : (0 : G) ∈ l.source)
    (p : ℕ) (q : L) (hq : q ≠ 0) (hsmall : ‖q‖ < 1)
    (u : G → V) (hu : u 0 = 0)
    (lim : ∀ᶠ x in 𝓝 (0 : G), Tendsto (fun n : ℕ => (q ^ n)⁻¹ • u (p ^ n • x)) atTop (𝓝 (l x)))
    (quad : ∀ᶠ z in 𝓝 (0 : G × G), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖u (p ^ n • z.1 + p ^ n • z.2) - (u (p ^ n • z.1) + u (p ^ n • z.2))‖ ≤ C * (‖q‖ ^ n) ^ 2)
    (e : V → G) (inv : ∀ᶠ x in 𝓝 (0 : V), e x ∈ l.source ∧ l (e x) = x) :
    e =ᶠ[𝓝 0] l.symm ∧ ContinuousAt e 0 ∧ e 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : V × V), e (z.1 + z.2) = e z.1 + e z.2 := by
  refine n7_exp_of_log_limits l hl (fun n x => (q ^ n)⁻¹ • u (p ^ n • x)) (by intro n; simp [hu]) lim ?_ e inv
  filter_upwards [quad] with z hz
  obtain ⟨C,hC⟩ := hz
  simpa only [smul_add, smul_sub] using n7_scaled_error q hq hsmall C
    (fun n => u (p ^ n • z.1 + p ^ n • z.2) - (u (p ^ n • z.1) + u (p ^ n • z.2))) hC
end Q484.AddGauss
