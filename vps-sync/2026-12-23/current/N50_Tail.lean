import N50_Moment
import N50_Slack
import Q484Recovery118
import Q484.Spectral.SweepSelection
import Q484.Spectral.SweepThresholdRates

namespace Q484.Spectral
open Filter Real
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 3000000

theorem n50_tail {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (e : Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3))
    (E : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ)
    (b q : ℕ) (ε l u : ℝ) (hR : 0 < R)
    (he : Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (hl : log (1 + 3 * ε) / log 2 < l) :
    let N := R^(r+2)
    let C := ∑ a, ((P a).sites.card : ℝ) * r * Real.logb 2 (P a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    Tendsto rate atTop atTop ∧
    ∃ w : latticeDraw c seq, ∀ x y,
      ‖sweepTail l (latticeSweepValue c seq ord e E) w x y‖ ≤
        (2 : ℝ)^(n50Capacity P / 2) * ((2 : ℝ)^(-l)*(1+3*ε))^(R*N) ∧
      ‖sweepTail l (latticeSweepValue c seq ord e E) w x y‖ ≤
        (2 : ℝ)^(-(rate R) * N) := by
  intro N C rate
  have he0 : 0 ≤ ε := he ▸ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have cap : n50Capacity P ≤ C * N := by
    have h := n50_capacity_bound P c hR
    rw [(n50_counts r R hR).2] at h
    exact h
  obtain ⟨hp,hr⟩ := sweep_threshold_factor he0 hl
  obtain ⟨tends,bounds⟩ := sweep_common_rate b q u _ C hq hu hp hr
  obtain ⟨Ω, fin, ne, draw, moment⟩ := n50_moment c seq ord e E ε he
  letI := fin
  letI := ne
  let V := fun (s : Finset (Fin (R*N))) (w : Ω) =>
    latticeSweepValue c seq ord e E s (draw w)
  obtain ⟨w, hw⟩ := sweepSelection ε l (n50Capacity P) he0 V (by
    intro s _
    have h := (Real.sqrt_le_iff.mp (moment s)).2
    rw [mul_comm (Fintype.card Ω : ℝ)]
    exact (div_le_iff₀ (by positivity : 0 < (Fintype.card Ω : ℝ))).mp h)
  refine ⟨tends, draw w, fun x y => ?_⟩
  have same : sweepTail l (latticeSweepValue c seq ord e E) (draw w) = sweepTail l V w := by
    simp only [sweepTail, Finset.sum_apply, V, N]
  rw [same]
  exact ⟨hw x y, (hw x y).trans (bounds R N (n50Capacity P) cap).1⟩

#print axioms n50_tail
end Q484.Spectral
