import Q484.MovingCompare.OrbitFamily
import Q484.Upper.NodeGalois

namespace Q484.SingleCrystal
open Q484.MovingCompare
open Q484.Scales Q484.Upper Finset Filter
open scoped Classical

set_option maxHeartbeats 3200000 in
theorem eventual_curve_chains {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (degree : ℕ) :
    ∀ᶠ n in atTop, ∀ {F K Γ : Type} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
      [Fintype (K ≃ₐ[F] K)] (P : Q484.Spectral.PlanarInput Γ)
      (fw : Q484.Local.complexBallApproximation K) (event : (K ≃ₐ[F] K) → Prop),
      (∀ g, event g → g ≠ 1) →
      OrbitStream event (auxU k (m n)) (m n) degree
        ((m n:ℝ)*smoothR (m n)^C) (smoothR (m n)) (precision a (m n) (D n)) →
      ∃ j : JetInput event (auxU k (m n)) (m n) degree
          ((m n:ℝ)*smoothR (m n)^(C+1)) (precision a (m n) (D n)),
        ∀ g, event g → Nonempty (ChainData j.τ g j.base (j.model g) (precision a (m n) (D n))) := by
  have hC' : 0 < C+1 := by positivity
  filter_upwards [moving_cost_profile scale hk ha (C+1),cost_slack scale hk hC' a,
    scale.m_top.eventually (grid_size hk degree),scale.m_top.eventually (field_cost hk degree),
    (scale.U_R k 1 hC').def zero_lt_one,scale.m_top.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop 106),
    scale.m_top.eventually (U_pos k),scale.D_top.eventually (eventually_ge_atTop 1)]
    with n cost slack hdeg hfield hu hm hU hu' hD
  intro F K Γ _ _ _ _ _ _ _ _ _ P fw event hne v
  have hs := v.stream
  rw [mul_assoc, ← Real.rpow_add_one (smoothR_pos _).ne'] at hs
  obtain ⟨s⟩ := hs
  obtain ⟨w⟩ := s.arithmetic (Q484.Division.discCover_of_fw fw)
  obtain ⟨y⟩ := w.shifts (by unfold precision; positivity) slack.1
    (by simpa only [Real.rpow_natCast] using slack.2)
  obtain ⟨b⟩ := y.budget
  obtain ⟨d⟩ := b.digits P (b.hK.trans hdeg)
  obtain ⟨j⟩ := d.raw.jets hu'
  exact ⟨j, fun g hg => j.chain g (hne g hg) hg⟩

end Q484.SingleCrystal
