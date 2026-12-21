import JTree1606Scale
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

def scaleTarget1606 (T : ImageTarget) (a : ℝ) : ImageTarget where
  Y := T.Y
  dist x y := a * T.dist x y
  cost S _ x D _ V := a * T.cost S x D V

theorem scaleTargetOrdinary1606 (T : ImageTarget) (ht : T.ordinary) {a : ℝ} (ha : 0 < a) :
    (scaleTarget1606 T a).ordinary := by
  refine ⟨fun x y => mul_nonneg ha.le (ht.nonneg x y),?_,?_,?_,?_,?_,?_⟩
  · intro x
    exact (congrArg (a * ·) (ht.self x)).trans (mul_zero a)
  · intro S _ x D _
    exact (congrArg (a * ·) (ht.zero S x D)).trans (mul_zero a)
  · intro S _ x D _ V h
    exact (congrArg (a * ·) (ht.collapse S x D V h)).trans (mul_zero a)
  · intro S _ x y D _ V h
    simpa only [scaleTarget1606,mul_add,Finset.mul_sum,mul_assoc] using
      mul_le_mul_of_nonneg_left (ht.transport S x y D V h) ha.le
  · intro S _ _ x
    obtain ⟨Q,t,hn,hv,hg⟩ := ht.normal S x
    refine ⟨Q,a*t,mul_nonneg ha.le hn,?_,?_⟩
    · intro D _ V h
      exact (congrArg (a * ·) (hv D V h)).trans (mul_assoc _ _ _).symm
    · intro I _ e D _ V h
      exact (congrArg (a * ·) (hg I e D V h)).trans (mul_assoc _ _ _).symm
  · intro r x i j h
    exact congrArg (a * ·) (ht.wire x i j h)

private theorem scaledLimit1606 {X : Type} [MetricSpace X] [CompleteSpace X]
    (d : X → X → ℝ) (hd : ∀ x y, d x y = dist x y) {a : ℝ} (ha : 0 < a)
    (u : ℕ → X) (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n,
      a * d (u i) (u j) < ε) :
    ∃ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, a * d (u i) x < ε := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨n,hn⟩ := h (a*ε) (mul_pos ha he)
    refine ⟨n,fun i hi j hj => ?_⟩
    rw [← hd]
    exact (mul_lt_mul_iff_right₀ ha).mp (hn i hi j hj)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/a) (div_pos he ha)] with i hi
  rw [hd,mul_comm]
  exact (lt_div_iff₀ ha).mp hi

theorem scaleTargetComplete1606 (T : ImageTarget) (ht : T ∈ completeOrdinaryTargetsN6)
    {a : ℝ} (ha : 0 < a) : scaleTarget1606 T a ∈ completeOrdinaryTargetsN6 := by
  obtain ⟨ord,m,c,ne,hd,geo⟩ := ht
  letI : MetricSpace T.Y := m
  letI : CompleteSpace T.Y := c
  have lim := scaledLimit1606 T.dist hd ha
  let scaled : MetricSpace T.Y := {
    dist := fun x y => a * T.dist x y
    dist_self := fun x => by simp [ord.self]
    dist_comm := fun x y => by rw [hd,hd,dist_comm]
    dist_triangle := fun x y z => by
      rw [← mul_add,hd,hd,hd]
      exact mul_le_mul_of_nonneg_left (dist_triangle x y z) ha.le
    eq_of_dist_eq_zero := by
      intro x y h
      exact dist_eq_zero.mp ((hd x y).symm.trans ((mul_eq_zero.mp h).resolve_left ha.ne')) }
  refine ⟨scaleTargetOrdinary1606 T ord ha,scaled,?_,ne,fun _ _ => rfl,?_⟩
  · letI : MetricSpace (scaleTarget1606 T a).Y := scaled
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨x,hx⟩ := lim u (Metric.cauchySeq_iff.mp hu)
    exact ⟨x,Metric.tendsto_nhds.mpr hx⟩
  · intro u v t h0 h1
    obtain ⟨w,hw⟩ := geo u v t h0 h1
    refine ⟨w,fun b => ?_⟩
    change (a*T.dist w b)^2 ≤ (1-t)*(a*T.dist u b)^2 + t*(a*T.dist v b)^2 -
      t*(1-t)*(a*T.dist u v)^2
    simp only [hd,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (hw b) (sq_nonneg a)]
end
end Q484.Unnumbered20
