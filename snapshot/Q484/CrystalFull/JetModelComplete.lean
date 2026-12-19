import Q484.CrystalFull.JetModelInterpolateBall

namespace Q484.CrystalFull
open Filter IsLocalRing Q484.Crystal
variable (K : Type*) [NormedField K] [IsUltrametricDist K]

-- Use the principal-ideal argument of TraceTransportBallComplete with the
-- initial polynomial error as generator, without a discrete valuation.
theorem jetModelComplete_mem (p : traceTransportBall K) (hp : 0 < ‖(p : K)‖)
    (n : ℕ) (x : traceTransportBall K) :
    x ∈ (Ideal.span {p}) ^ n ↔ ‖(x : K)‖ ≤ ‖(p : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    change ‖(p : K) ^ n * (z : K)‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg hp.le _) z.property
  · intro hx
    have hn := pow_pos hp n
    rw [← norm_pow] at hn
    have hm : (x : K) / (p : K) ^ n ∈ traceTransportBall K := by
      change ‖(x : K) / (p : K) ^ n‖ ≤ 1
      rw [norm_div, div_le_one hn, norm_pow]
      exact hx
    refine ⟨⟨_, hm⟩, ?_⟩
    apply Subtype.ext
    change (x : K) = (p : K) ^ n * ((x : K) / (p : K) ^ n)
    rw [mul_comm, div_mul_cancel₀ _ (norm_pos_iff.mp hn)]

theorem jetModelComplete_principal [CompleteSpace K] (p : traceTransportBall K)
    (hp : 0 < ‖(p : K)‖) (hlt : ‖(p : K)‖ < 1) :
    IsAdicComplete (Ideal.span {p}) (traceTransportBall K) where
  haus' x h := by
    apply Subtype.ext
    change (x : K) = 0
    by_contra hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
    apply hn.not_ge
    apply (jetModelComplete_mem K p hp n x).mp
    simpa [SModEq.sub_mem] using h n
  prec' f h := by
    have bound (m n : ℕ) (hmn : m ≤ n) :
        ‖(f m : K) - (f n : K)‖ ≤ ‖(p : K)‖ ^ m := by
      apply (jetModelComplete_mem K p hp m (f m - f n)).mp
      simpa [SModEq.sub_mem] using h hmn
    have hc : CauchySeq (fun n => (f n : K)) := by
      apply Metric.cauchySeq_iff'.mpr
      intro ε hε
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hlt
      refine ⟨m, fun n hn => ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact (bound m n hn).trans_lt hm
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    have hx' : ‖x‖ ≤ 1 := le_of_tendsto' hx.norm (fun n => (f n).property)
    refine ⟨⟨x, hx'⟩, ?_⟩
    intro m
    suffices f m - (⟨x, hx'⟩ : traceTransportBall K) ∈
        (Ideal.span {p}) ^ m by
      simpa [SModEq.sub_mem] using this
    apply (jetModelComplete_mem K p hp m _).mpr
    change ‖(f m : K) - x‖ ≤ ‖(p : K)‖ ^ m
    exact le_of_tendsto (tendsto_const_nhds.sub hx).norm
      ((eventually_ge_atTop m).mono (fun n hn => bound m n hn))

theorem jetModelComplete_henselian [CompleteSpace K] [IsLocalRing (traceTransportBall K)] :
    HenselianRing (traceTransportBall K) (maximalIdeal (traceTransportBall K)) := by
  let _ : HenselianLocalRing (traceTransportBall K) := by
    constructor
    intro f hm a ha hd
    let x := f.eval a
    have hlt : ‖(x : K)‖ < 1 := by
      have hx : ‖(x : K)‖ ≤ 1 := x.property
      by_contra h
      rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at ha
      exact ha (jetModelInterpolate_unit x (le_antisymm hx (le_of_not_gt h)))
    by_cases hz : (x : K) = 0
    · exact ⟨a,show x = 0 from Subtype.ext hz,by simp⟩
    let _ := jetModelComplete_principal K x (norm_pos_iff.mpr hz) hlt
    have hle : Ideal.span {x} ≤ maximalIdeal (traceTransportBall K) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
    obtain ⟨z,hz',he⟩ := HenselianRing.is_henselian (I := Ideal.span {x}) f hm a
      (Ideal.subset_span (Set.mem_singleton x)) (hd.map (Ideal.Quotient.mk _))
    exact ⟨z,hz',hle he⟩
  infer_instance

end Q484.CrystalFull
