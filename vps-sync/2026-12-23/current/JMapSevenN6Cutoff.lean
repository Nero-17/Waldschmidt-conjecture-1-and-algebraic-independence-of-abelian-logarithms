import JMapSevenN6SameSectionPole
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ContDiff Topology NNReal
namespace Q484.Projection
open Q484.Geometry ProjectiveChart Q484.PositiveSection Q484.Arch
  Q484.Readout Q484.TangentBase Q484.Spread MeasureTheory
attribute [local instance] sectionAlgebra fieldPointTopology VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def n6Cut (eta : ℝ) (r : V → ℝ) (x : V) : ℝ :=
  Real.smoothTransition (eta⁻¹ * (r x - eta))

theorem n6Cut_zero {eta : ℝ} (he : 0 < eta) {r : V → ℝ} {x : V}
    (hx : r x ≤ eta) : n6Cut eta r x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))

theorem n6Cut_one {eta : ℝ} (he : 0 < eta) {r : V → ℝ} {x : V}
    (hx : 2 * eta ≤ r x) : n6Cut eta r x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_inv_mul_iff₀ he).mpr (by linarith))

def n6Anti (L : V →L[ℝ] ℂ) : V →L[ℝ] ℂ :=
  (2 : ℝ)⁻¹ • (L + Complex.I • L.comp (Complex.I • ContinuousLinearMap.id ℝ V))

def n6Dbar (p : V → ℂ) (x : V) := n6Anti (fderiv ℝ p x)

private theorem n6Anti_le (L : V →L[ℝ] ℂ) : ‖n6Anti L‖ ≤ ‖L‖ := by
  let J := Complex.I • ContinuousLinearMap.id ℝ V
  have hj : ‖J‖ ≤ 1 := by
    unfold J
    rw [norm_smul,Complex.norm_I,one_mul]
    exact ContinuousLinearMap.norm_id_le
  have hc : ‖Complex.I • L.comp J‖ ≤ ‖L‖ := by
    rw [norm_smul,Complex.norm_I,one_mul]
    exact (L.opNorm_comp_le J).trans (mul_le_of_le_one_right (norm_nonneg _) hj)
  change ‖(2 : ℝ)⁻¹ • (L + Complex.I • L.comp J)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  linarith [norm_add_le L (Complex.I • L.comp J)]

private theorem n6Anti_holo (p : V → ℂ) (x : V) (hp : DifferentiableAt ℂ p x) (a : ℝ)
    (R : V →L[ℝ] ℂ) : n6Anti (a • fderiv ℝ p x + R) = n6Anti R := by
  rw [hp.fderiv_restrictScalars ℝ]
  ext v : 1
  let L := fderiv ℂ p x
  change (2 : ℝ)⁻¹ • (a • L v + R v + Complex.I * (a • L (Complex.I • v) + R (Complex.I • v))) =
    (2 : ℝ)⁻¹ • (R v + Complex.I * R (Complex.I • v))
  apply congrArg (fun z : ℂ => (2 : ℝ)⁻¹ • z)
  simp only [map_smul, Complex.real_smul, smul_eq_mul]
  linear_combination ((a : ℂ) * L v) * Complex.I_sq

private theorem n6Dbar_holo {p : V → ℂ} {x : V} (hp : DifferentiableAt ℂ p x) :
    n6Dbar p x = 0 := by
  have h := n6Anti_holo p x hp 1 0
  rw [one_smul,add_zero] at h
  apply h.trans
  apply norm_le_zero_iff.mp
  exact (n6Anti_le (0 : V →L[ℝ] ℂ)).trans_eq norm_zero

private theorem n6TransitionBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have h : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) h.norm.continuousOn
  exact ⟨_,norm_nonneg (deriv Real.smoothTransition x),fun _ ht => hx ht⟩

private theorem n6Cut_smooth {eta : ℝ} (he : 0 < eta) {r : V → ℝ} (hr : Continuous r)
    (hs : ∀ x, 0 < r x → ContDiffAt ℝ ∞ r x) : ContDiff ℝ ∞ (n6Cut eta r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : r x < eta
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(hr.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    exact n6Cut_zero he (le_of_lt hy)
  exact Real.smoothTransition.contDiffAt.comp x
    (show ContDiffAt ℝ ∞ (fun y => eta⁻¹ * (r y - eta)) x from
      contDiffAt_const.mul ((hs x (he.trans_le (le_of_not_gt hx))).sub contDiffAt_const))

private theorem n6Cut_deriv {eta C D : ℝ} (he : 0 < eta)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ C)
    {r : V → ℝ} {x : V} (hr : DifferentiableAt ℝ r x) (hd : ‖fderiv ℝ r x‖ ≤ D)
    (lo : eta ≤ r x) (hi : r x ≤ 2 * eta) :
    ‖fderiv ℝ (n6Cut eta r) x‖ ≤ C * (eta⁻¹ * D) := by
  let t := eta⁻¹ * (r x - eta)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr lo), (inv_mul_le_iff₀ he).mpr (by linarith)⟩
  have h : HasFDerivAt (fun y => eta⁻¹ * (r y - eta)) (eta⁻¹ • fderiv ℝ r x) x :=
    (hr.hasFDerivAt.sub_const eta).const_smul eta⁻¹
  have hs : DifferentiableAt ℝ Real.smoothTransition t :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)
  have eq : fderiv ℝ (n6Cut eta r) x =
      deriv Real.smoothTransition t • (eta⁻¹ • fderiv ℝ r x) :=
    (hs.hasDerivAt.comp_hasFDerivAt x h).fderiv
  rw [eq,norm_smul,norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
  exact mul_le_mul (hc t ht) (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity) ((norm_nonneg _).trans (hc t ht))

/-- In a holomorphic frame of metric weight a, the norm of h is r. -/
def N6CutoffEstimate (r a : V → ℝ) (f h : V → ℂ) (eta : ℝ) (M : ℕ) (bound : ℝ) : Prop :=
  let χ := n6Cut eta r
  let p := fun x => χ x • (f x * h x ^ M)
  let rhs := fun x => (a x)^M • n6Dbar p x
  ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, r x ≤ eta → χ x = 0 ∧ p x = 0) ∧
    (∀ x, 2 * eta ≤ r x → χ x = 1 ∧ p x = f x * h x ^ M) ∧
    ContDiff ℝ ∞ p ∧
    tsupport (n6Dbar p) ⊆ r ⁻¹' Set.Icc eta (2 * eta) ∧
    (∀ x, 0 < r x → n6Dbar p x =
      n6Anti ((fderiv ℝ χ x).smulRight (f x * h x ^ M))) ∧
    (∀ x, ‖rhs x‖ ≤ bound) ∧
    ∀ [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
      (vol : Measure V) [IsFiniteMeasure vol],
      eLpNorm rhs 2 vol ≤ vol Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal bound

private theorem n6Cutoff_est {r a : V → ℝ} {f h : V → ℂ}
    {eta C D B : ℝ} (he : 0 < eta) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ C)
    (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x)
    (hr : Continuous r) (heq : ∀ x, r x = ‖h x‖ * a x)
    (hs : ∀ x, 0 < r x → ContDiffAt ℝ ∞ r x)
    (hd : ∀ x, 0 < r x → ‖fderiv ℝ r x‖ ≤ D)
    (hf : ∀ x, 0 < r x → AnalyticAt ℂ f x)
    (hh : ∀ x, 0 < r x → AnalyticAt ℂ h x)
    (hb : ∀ x, eta ≤ r x → ‖f x‖ ≤ B) (M : ℕ) :
    N6CutoffEstimate r a f h eta M (C * D * eta⁻¹ * (2 * eta)^M * B) := by
  unfold N6CutoffEstimate
  intro χ p rhs
  let g := fun x => f x * h x ^ M
  have hχ : ContDiff ℝ ∞ χ := n6Cut_smooth he hr hs
  have hg (x) (hx : 0 < r x) : AnalyticAt ℂ g x := (hf x hx).mul ((hh x hx).pow M)
  have low (x) (hx : r x ≤ eta) : χ x = 0 ∧ p x = 0 := by
    have hz : χ x = 0 := n6Cut_zero he hx
    exact ⟨hz,show χ x • g x = 0 by rw [hz,zero_smul]⟩
  have high (x) (hx : 2 * eta ≤ r x) : χ x = 1 ∧ p x = g x := by
    have hz : χ x = 1 := n6Cut_one he hx
    exact ⟨hz,show χ x • g x = g x by rw [hz,one_smul]⟩
  have below (x) (hx : r x < eta) : p =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [(hr.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    exact (low y (le_of_lt hy)).2
  have smooth : ContDiff ℝ ∞ p := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : r x < eta
    · exact contDiffAt_const.congr_of_eventuallyEq (below x hx)
    have hg' : ContDiffAt ℂ ∞ g x := (hg x (he.trans_le (le_of_not_gt hx))).contDiffAt
    exact hχ.contDiffAt.smul (hg'.restrict_scalars ℝ)
  have off (x) (hx : x ∉ r ⁻¹' Set.Icc eta (2 * eta)) : n6Dbar p x = 0 := by
    by_cases lo : r x < eta
    · unfold n6Dbar
      rw [(below x lo).fderiv_eq]
      exact n6Dbar_holo (p := fun _ : V => (0 : ℂ)) (x := x)
        (differentiableAt_const _)
    have hi : 2 * eta < r x := lt_of_not_ge fun h => hx ⟨le_of_not_gt lo,h⟩
    have eq : p =ᶠ[𝓝 x] g := by
      filter_upwards [(hr.tendsto x).eventually (lt_mem_nhds hi)] with y hy
      exact (high y (le_of_lt hy)).2
    unfold n6Dbar
    rw [eq.fderiv_eq]
    exact n6Dbar_holo (hg x (he.trans_le (le_of_not_gt lo))).differentiableAt
  have formula (x) (hx : 0 < r x) : n6Dbar p x =
      n6Anti ((fderiv ℝ χ x).smulRight (g x)) := by
    have dg := (hg x hx).differentiableAt
    change n6Anti (fderiv ℝ (fun y => χ y • g y) x) = _
    rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (dg.restrictScalars ℝ)]
    exact n6Anti_holo g x dg _ _
  have bound (x) : ‖rhs x‖ ≤ C * D * eta⁻¹ * (2 * eta)^M * B := by
    change ‖a x ^ M • n6Dbar p x‖ ≤ _
    by_cases hx : x ∈ r ⁻¹' Set.Icc eta (2 * eta)
    · have lo : eta ≤ r x := hx.1
      have hi : r x ≤ 2 * eta := hx.2
      have pos := he.trans_le lo
      have dc := n6Cut_deriv he hc ((hs x pos).differentiableAt (by simp)) (hd x pos) lo hi
      rw [formula x pos,norm_smul,Real.norm_of_nonneg (pow_nonneg (ha0 x) M)]
      refine (mul_le_mul_of_nonneg_left (n6Anti_le _) (pow_nonneg (ha0 x) M)).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      change a x ^ M * (‖fderiv ℝ χ x‖ * ‖f x * h x ^ M‖) ≤ _
      rw [norm_mul,norm_pow]
      calc
        _ = ‖fderiv ℝ χ x‖ * (‖h x‖ * a x)^M * ‖f x‖ := by rw [mul_pow]; ring
        _ ≤ C * (eta⁻¹ * D) * (2 * eta)^M * B := by
          rw [← heq x]
          have hr0 : 0 ≤ r x := pos.le
          exact mul_le_mul (mul_le_mul dc (pow_le_pow_left₀ hr0 hi M)
            (pow_nonneg hr0 M) (by positivity)) (hb x lo) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [off x hx,norm_smul,norm_zero,mul_zero]
      positivity
  refine ⟨hχ,fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    low,high,smooth,?_,formula,bound,?_⟩
  · apply closure_minimal _ (isClosed_Icc.preimage hr)
    intro x hx
    by_contra hn
    exact hx (off x hn)
  intro meas borel count vol fin
  have hf' := smooth.continuous_fderiv (by simp)
  have cont : Continuous rhs := by
    unfold rhs n6Dbar n6Anti
    have ci : Continuous (fun _ : V => Complex.I) := continuous_const
    have c2 : Continuous (fun _ : V => (2 : ℝ)⁻¹) := continuous_const
    exact (ha.pow M).smul (c2.smul (hf'.add
      (ci.smul (hf'.clm_comp_const (Complex.I • ContinuousLinearMap.id ℝ V)))))
  have measurable : AEStronglyMeasurable rhs vol := cont.aestronglyMeasurable
  simpa only [ENNReal.toReal_ofNat] using
    (eLpNorm_le_of_ae_bound (p := 2) measurable
      (Filter.Eventually.of_forall bound))

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

/-- The analytic frame data remain explicit: a smooth positive weight,
a Lipschitz section norm and holomorphic local representatives on its
positive locus. The growth estimate uses the same section s at every point. -/
theorem n6Cutoff (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e] (i : J)
    (he : e ≫ projection J K = A.variety.hom)
    (L : A.variety.left.Modules) (t : J → Γ(L,⊤))
    (hd : e ⁻¹ᵁ U K i = n6SectionStalkOpen L (t i))
    (hr : ∀ j, e.appLE (U K i) (n6SectionStalkOpen L (t i)) hd.ge
      (sectionEquiv K i (ratio K i j)) = n6SectionRatio L t i j)
    (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι) :
    ∃ (d : ℕ) (B C₀ : ℝ), 0 ≤ B ∧ 0 ≤ C₀ ∧
      ∀ (m : Fin n → ℤ) (R eta : ℝ), 0 ≤ R → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ R) →
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
        (h f : V → ℂ) (a : V → ℝ) (D : ℝ≥0),
      let r := fun x => ‖h x‖ * a x
      ContDiff ℝ ∞ a → (∀ x, 0 < a x) → LipschitzWith D r →
      (∀ x, 0 < r x → AnalyticAt ℂ h x) →
      (∀ x, 0 < r x → AnalyticAt ℂ f x) →
      (∀ x, 0 < r x → ∃ φ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] ℂ,
        r x = ‖frame (fun j => n6SectionRatioRes L t i j hd.le) φ‖ ∧
        f x = character P exp m (E.chartLiftPoint ((affine_U K i).preimage e)
          (n6FrameBase A.variety _ ((affine_U K i).preimage e)) s hs φ)) →
      ∀ M : ℕ, N6CutoffEstimate r a f h eta M
        (C₀ * D * eta⁻¹ * (2 * eta)^M * Real.exp (B * R * (eta ^ d)⁻¹)) := by
  obtain ⟨d,B,hB,pole⟩ := (n6SameSectionPole hexp onto C good P ker e i he L t hd hr s hs).1
  obtain ⟨C₀,hC,hder⟩ := n6TransitionBound
  refine ⟨d,B,C₀,hB,hC,?_⟩
  intro m R eta hR heta hm V normV spaceV h f a D r ha ha0 lip hh hf rep M
  refine n6Cutoff_est heta hC D.coe_nonneg (Real.exp_pos _).le hder ha.continuous
    (fun x => (ha0 x).le) lip.continuous (fun _ => rfl) ?_
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ lip) hf hh ?_ M
  · intro x hx
    have hn : h x ≠ 0 := by
      intro hz
      change 0 < ‖h x‖ * a x at hx
      simp [hz] at hx
    have smooth : ContDiffAt ℂ ∞ h x := (hh x hx).contDiffAt
    exact ((smooth.restrict_scalars ℝ).norm ℂ hn).mul ha.contDiffAt
  · intro x hx
    obtain ⟨φ,eq,ef⟩ := rep x (heta.trans_le hx)
    rw [ef]
    exact (pole m R eta hR heta hm φ (hx.trans_eq eq)).1

#print axioms n6Cutoff
end
end Q484.Projection
