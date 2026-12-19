import Q484.Crystal.ExceptionNeroFixedUniqueExtend
import Q484.MixedSlots.ThreeGridZeroStrongPatchedN7

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology MvPolynomial

theorem fixedUniqueRawApprox {L U V ι Ω I : Type} [Field L] [NormedField U]
    [Finite V] [Finite Ω] [Finite I] {Kv : V → Type} [∀ v, NormedField (Kv v)]
    (τ : L →+* U) (hd : DenseRange τ) (f : ∀ v, U →+* Kv v)
    (hf : ∀ v, Isometry (f v)) (Γ : ι → U)
    (raw : ∀ v, Ω → Matrix I I (MvPolynomial ι (Kv v)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ι → L, ∀ v t i j,
      ‖eval (fun a => f v (τ (x a))) (raw v t i j) -
        eval (fun a => f v (Γ a)) (raw v t i j)‖ < ε := by
  classical
  have approx : ∀ a, ∃ s : ℕ → L, Tendsto (fun n => τ (s n)) atTop (𝓝 (Γ a)) := by
    intro a
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (hd (Γ a))
    choose y hy using hs
    exact ⟨y, by simpa only [hy] using ht⟩
  choose x hx using approx
  have good : ∀ᶠ n in atTop, ∀ v t i j,
      ‖eval (fun a => f v (τ (x a n))) (raw v t i j) -
        eval (fun a => f v (Γ a)) (raw v t i j)‖ < ε := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun t =>
      eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have cont : ∀ p : MvPolynomial ι (Kv v),
        Continuous (fun z : ι → Kv v => eval z p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp only [eval_C]; exact continuous_const
      | add p q hp hq => simp only [map_add]; exact hp.add hq
      | mul_X p a hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply a)
    have lim : Tendsto (fun n a => f v (τ (x a n))) atTop (𝓝 (fun a => f v (Γ a))) :=
      tendsto_pi_nhds.mpr fun a => ((hf v).continuous.tendsto _).comp (hx a)
    have h := ((cont (raw v t i j)).tendsto _).comp lim
    simpa only [Function.comp_apply, dist_eq_norm] using Metric.tendsto_nhds.mp h ε hε
  obtain ⟨n,hn⟩ := good.exists
  exact ⟨fun a => x a n, hn⟩

end Q484.Crystal.NeroFirstCopy
