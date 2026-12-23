import Q484.Tubes.RealAtlas
import Q484.Tubes.Displacement
import Q484.Tubes.Cells
import Q484.Tubes.Rows
import Q484.ChartFull.Tube

namespace Q484.ChartFull
open MeasureTheory Q484.Tubes
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

abbrev n6Volume (d : ℕ) := Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
def n6Cube (d : ℕ) := Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)

variable {d : ℕ}

def n6Bad (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a η : ℝ) :=
  {x ∈ n6Cube d | (∃ (y : Fin d → ℝ) (t : ℝ), |a-t| ≤ η ∧ dist x y ≤ η ∧
      f (y + t • b) ≤ η) ∨ ∃ k, x k ≤ η ∨ 1-η ≤ x k}

theorem n6Bad_grid {H : Type} [Fintype H] {N : ℕ} (hN : 0 < N)
    (grid : H ≃ (Fin d → Fin N)) (f : (Fin d → ℝ) → ℝ)
    (b : Fin d → ℝ) (a η : ℝ) (j : H) :
    (fun k => (grid j k).val / (N : ℝ)) ∈ n6Bad f b a η ↔
      j ∈ enlargedRows grid f b a η := by
  have hc : (fun k => (grid j k).val / (N : ℝ)) ∈ n6Cube d := by
    intro k _
    exact ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < N)).mpr
      (by exact_mod_cast (grid j k).isLt)⟩
  simp only [n6Bad,Set.mem_setOf_eq,hc,true_and,enlargedRows,polarRows,edgeRows,
    Finset.mem_union,Finset.mem_filter,Finset.mem_univ]

private def face (k : Fin d) (l u : ℝ) :=
  Set.pi Set.univ (fun i => if i = k then Set.Icc l u else Set.Ico (0:ℝ) 1)

private theorem face_vol (k : Fin d) (l u : ℝ) :
    n6Volume d (face k l u) = ENNReal.ofReal (u-l) := by
  unfold face n6Volume
  rw [Measure.pi_pi, Finset.prod_eq_single k]
  · simp [Real.volume_Icc]
  · intro j _ hj
    simp [hj,Real.volume_Ico]
  · simp

private theorem edge_vol {η : ℝ} (hη : 0 < η) :
    n6Volume d {x ∈ n6Cube d | ∃ k, x k ≤ η ∨ 1-η ≤ x k} ≤
      ENNReal.ofReal (2 * (d:ℝ) * η) := by
  let F := fun k : Fin d => face k 0 η ∪ face k (1-η) 1
  have sub : {x ∈ n6Cube d | ∃ k, x k ≤ η ∨ 1-η ≤ x k} ⊆ ⋃ k, F k := by
    rintro x ⟨hx,k,hk⟩
    have h (i) := hx i (Set.mem_univ i)
    apply Set.mem_iUnion.mpr
    refine ⟨k,?_⟩
    rcases hk with hlow|hhigh
    · left
      intro i _
      change x i ∈ (if i = k then Set.Icc 0 η else Set.Ico (0:ℝ) 1)
      split
      · subst i
        exact ⟨(h k).1,hlow⟩
      · exact h i
    · right
      intro i _
      change x i ∈ (if i = k then Set.Icc (1-η) 1 else Set.Ico (0:ℝ) 1)
      split
      · subst i
        exact ⟨hhigh,(h k).2.le⟩
      · exact h i
  refine (measure_mono sub).trans ((measure_iUnion_le F).trans ?_)
  rw [tsum_fintype,show 2 * (d:ℝ) * η = ∑ _ : Fin d, (η+η) by simp <;> ring,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_le_sum fun k _ => (measure_union_le _ _).trans ?_
  rw [face_vol,face_vol,sub_zero,sub_sub_cancel,ENNReal.ofReal_add hη.le hη.le]

theorem n6TubeContinuousUnion {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a η B L : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (ha : |a| ≤ 1) (hη : 0 < η) (lip : ∀ x y, f x - f y ≤ L * dist x y)
    (box : ι → RealBox (n6Volume d) X f)
    (cover : Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B) ⊆ ⋃ i, (box i).domain) :
    let θ := η + L * ((1+B)*η)
    n6Volume d (n6Bad f b a η) ≤ ENNReal.ofReal
      ((∑ i, (box i).cost * ((2 / (box i).unit) * θ) ^ (1 / ((box i).order : ℝ))) +
        2 * (d:ℝ) * η) := by
  intro θ
  have ht : 0 < θ := by unfold θ; positivity
  let D := {z : Fin d → ℝ | z - a • b ∈ n6Cube d}
  have cov : D ⊆ ⋃ i, (box i).domain := by
    intro z hz
    apply cover
    have h (k : Fin d) : -B ≤ z k ∧ z k ≤ 1+B := by
      have h1 : 0 ≤ z k - (a • b) k ∧ z k - (a • b) k < 1 := hz k (Set.mem_univ k)
      have h2 := abs_le.mp (marked_phase_bound b a B hb ha k)
      constructor <;> linarith
    exact ⟨fun k => (h k).1, fun k => (h k).2⟩
  have vol := real_atlas_bound box D cov ht
  rw [← measure_preimage_add_right (n6Volume d) (a • b)] at vol
  have sub : n6Bad f b a η ⊆
      (fun x => x + a • b) ⁻¹' (D ∩ {z | f z ≤ θ}) ∪
        {x ∈ n6Cube d | ∃ k, x k ≤ η ∨ 1-η ≤ x k} := by
    rintro x ⟨hx,hx'|edge⟩
    · obtain ⟨y,t,hat,hxy,hy⟩ := hx'
      left
      refine ⟨show x + a • b - a • b ∈ n6Cube d by simpa using hx,?_⟩
      have h := (lip (x + a • b) (y + t • b)).trans
        (mul_le_mul_of_nonneg_left (marked_displacement b x y a t η B hb hB hat hxy) hL)
      change f (x + a • b) ≤ η + L * ((1+B)*η)
      linarith
    · exact Or.inr ⟨hx,edge⟩
  have nn : 0 ≤ ∑ i, (box i).cost * ((2 / (box i).unit) * θ) ^ (1 / ((box i).order : ℝ)) := by
    apply Finset.sum_nonneg
    intro i _
    have hu := (box i).unit_pos
    exact mul_nonneg (box i).cost_nonneg (Real.rpow_nonneg (by positivity) _)
  rw [ENNReal.ofReal_add nn (by positivity)]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add vol (edge_vol hη)))

theorem n6TubeContinuousScale {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (B L A : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (lip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ box : RealBox (n6Volume d) X f, y ∈ interior box.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ R η : ℝ, 1 ≤ R → η ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume d (n6Bad f b a η) ≤
        ENNReal.ofReal (K * (R ^ A)⁻¹) := by
  obtain ⟨s,hs⟩ := real_finite_boxes isCompact_Icc localBox
  let box := fun i : ↥s => i.val
  obtain ⟨c,K,hc,hK,hdec⟩ := atlasDecay Finset.univ (fun i => (box i).cost)
    (fun i => 2 / (box i).unit) (fun _ => L) (fun _ => 1+B)
    (fun i => 2 * ((box i).order : ℝ)) A hA (fun i _ => (box i).cost_nonneg)
    (fun i _ => div_nonneg (by norm_num) (box i).unit_pos.le)
    (fun _ _ => hL) (fun _ _ => by positivity)
    (fun i _ => mul_pos (by norm_num) (by exact_mod_cast (box i).pos))
  refine ⟨max c A,K+2*d,hc.trans_le (le_max_left _ _),by positivity,?_⟩
  intro R η hR he a ha
  have hr : 0 < R := by linarith
  have inv (u : ℝ) (hu : u ≤ max c A) : (R ^ max c A)⁻¹ ≤ (R ^ u)⁻¹ := by
    rw [← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le]
    exact Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hu)
  have wide := he
  have sub : n6Bad f b a η ⊆ n6Bad f b a (R ^ max c A)⁻¹ := by
    rintro x ⟨hx,h|h⟩
    · obtain ⟨y,t,h₁,h₂,h₃⟩ := h
      exact ⟨hx,Or.inl ⟨y,t,h₁.trans wide,h₂.trans wide,h₃.trans wide⟩⟩
    · obtain ⟨k,hk⟩ := h
      exact ⟨hx,Or.inr ⟨k,hk.imp (fun h => h.trans wide)
        (fun h => (sub_le_sub_left wide 1).trans h)⟩⟩
  have hp : 0 < (R ^ max c A)⁻¹ := by positivity
  refine (measure_mono sub).trans ((n6TubeContinuousUnion f b a _ B L hb hB hL ha hp lip
    box hs).trans (ENNReal.ofReal_le_ofReal ?_))
  have hsum := hdec R 0 (R^c)⁻¹ hR rfl le_rfl (by rw [div_zero]; positivity)
  have pow (u : ℝ) : 2 / (2 * u) = 1 / u := by
    rw [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      mul_one, one_div]
  simp only [div_zero,zero_add,pow] at hsum

  rw [add_mul K]
  refine add_le_add (le_trans ?_ hsum)
    (mul_le_mul_of_nonneg_left (inv A (le_max_right _ _)) (by positivity))
  apply Finset.sum_le_sum
  intro i _
  have hu := (box i).unit_pos
  have hc' := inv c (le_max_left _ _)
  apply mul_le_mul_of_nonneg_left _ (box i).cost_nonneg
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (add_le_add hc' (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc' (by positivity)) hL)) (by positivity)

open AlgebraicGeometry Filter CategoryTheory
open scoped Topology TensorProduct CategoryTheory.MonObj NNReal
open Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout
private theorem continuousAnalytic {g : ℕ} {V G : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] (exp : V →+ G) (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : V)) (w : G → ℝ)
    (hne : ∃ x, w (label exp basis comparison x) ≠ 0)
    (hloc : ∀ x : Fin (g+1) → ℝ,
      ∃ (m : (Fin (g+1) → ℝ) → ℝ) (h : (Fin (g+1) → ℂ) → ℂ),
      ContDiffAt ℝ 1 m x ∧ 0 < m x ∧ AnalyticAt ℂ h (complexify x) ∧
      ∀ᶠ y in 𝓝 x, w (label exp basis comparison y) = m y * ‖h (complexify y)‖)
    (b : Fin (g+1) → ℝ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ R eps : ℝ, 1 ≤ R → eps ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume (g+1) (n6Bad (w ∘ label exp basis comparison) b a eps) ≤
        ENNReal.ofReal (K * (R ^ A)⁻¹) := by
  let f := w ∘ label exp basis comparison
  have hg : ∀ x, ¬ f =ᶠ[𝓝 x] 0 := by
    apply nonzero_germ f _ hne
    intro x
    obtain ⟨m,h,hm,hp,ha,he⟩ := hloc x
    exact ⟨m, h ∘ complexify, analytic_real_labels (x := x) (h := h) ha,
      (hm.continuousAt.eventually (lt_mem_nhds hp)).and he⟩
  obtain ⟨L,hL⟩ := label_lipschitz exp basis comparison inc w (fun x => by
    obtain ⟨m,h,hm,_,ha,he⟩ := hloc x
    have hr := analytic_real_labels (x := x) (h := h) ha
    exact ⟨m,h ∘ complexify,hm,hr.contDiffAt,he⟩)
  apply n6TubeContinuousScale (X := Fin g → ℝ) f b ‖b‖ L A
    (fun k => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b k)
    (norm_nonneg _) L.coe_nonneg hA
  · intro x y
    exact (le_abs_self (f x - f y)).trans (by rw [← Real.dist_eq]; exact hL.dist_le_mul x y)
  · intro y _
    obtain ⟨m,h,hm,hp,ha,he⟩ := hloc y
    exact real_analytic_box f hL.continuous.measurable y h ha (hg y)
      m hm.continuousAt hp he

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 3000000 in
private theorem continuousAmbient
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n g : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (w : fieldRows E.total ℂ → ℝ)
    (hne : ∃ x, w (label exp basis comparison x) ≠ 0)
    (hloc : ∀ x : Fin (g+1) → ℝ, ∃ (k M : ℕ)
      (U : (ambientBase E.total ℂ).left.Opens)
      (s : Γ((ambientBase E.total ℂ).left, U))
      (z : Fin k → Γ((ambientBase E.total ℂ).left, U)),
      pointSupport _ (ambientBasePoint (label exp basis comparison x).toMul) ∈ U ∧
      ∀ (p : fieldRows E.total ℂ) (hp : pointSupport _ (ambientBasePoint p.toMul) ∈ U),
      w p = ((Real.sqrt (1 + ∑ a, ‖sectionValue U (z a) (ambientBasePoint p.toMul).left hp‖ ^ 2))⁻¹ : ℝ)^M *
        ‖sectionValue U s (ambientBasePoint p.toMul).left hp‖)
    (b : Fin (g+1) → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R eps : ℝ, 1 ≤ R → eps ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume (g+1) (n6Bad (w ∘ label exp basis comparison) b a eps) ≤
        ENNReal.ofReal (C * (R ^ B)⁻¹) := by
  apply continuousAnalytic exp basis comparison inc w hne _ b B hB
  intro x
  classical
  obtain ⟨k,M,U,s,z,hx,hw⟩ := hloc x
  obtain ⟨h,ha,he⟩ := ambient_label hexp t basis comparison U s x hx
  choose F hF hf using fun a => ambient_label hexp t basis comparison U (z a) x hx
  let m := fun y : Fin (g+1) → ℝ =>
    ((Real.sqrt (1 + ∑ a, ‖F a (complexify y)‖ ^ 2))⁻¹ : ℝ)^M
  have hreal (a : Fin k) : ContDiffAt ℝ 1 (fun y => F a (complexify y)) x :=
    (analytic_real_labels (x := x) (h := F a) (hF a)).contDiffAt
  have hs : ContDiffAt ℝ 1 (fun y => 1 + ∑ a, ‖F a (complexify y)‖ ^ 2) x :=
    contDiffAt_const.add (ContDiffAt.sum (f := fun a y => ‖F a (complexify y)‖ ^ 2)
      (fun a _ => (hreal a).norm_sq ℂ))
  refine ⟨m,h,((hs.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)).pow M,
    by unfold m; positivity,ha,?_⟩
  filter_upwards [he, Filter.eventually_all.mpr hf] with y hy hfy
  obtain ⟨hp, hi⟩ := hy
  have hcoord (a : Fin k) : F a (complexify y) =
      sectionValue U (z a) (ambientBasePoint (label exp basis comparison y).toMul).left hp :=
    (hfy a).choose_spec
  have hval : h (complexify y) =
      sectionValue U s (ambientBasePoint (label exp basis comparison y).toMul).left hp := hi
  rw [hw _ hp]
  unfold m
  simp only [hcoord,hval]

theorem n6ContinuousProjective
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {Idx : Type} [Fintype Idx]
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : Fin (g+1) → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R eps : ℝ, 1 ≤ R → eps ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume (g+1)
        (n6Bad (fun x => projectiveNorm (projectPoint E e (label exp basis comparison x)) i) b a eps) ≤
        ENNReal.ofReal (C * (R ^ B)⁻¹) := by
  exact continuousAmbient hexp t basis comparison inc
    (fun p => projectiveNorm (projectPoint E e p) i)
    (projective_real hexp hs t basis comparison e i hi)
    (fun x => projective_local E e i (label exp basis comparison x)) b B hB

/-- The two sections may use different embeddings. The bad set is a union on
the original cube with a common phase, displacement and scale. -/
theorem n6TubePair (h E : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (A : ℝ)
    (hh : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R eps : ℝ, 1 ≤ R → eps ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume d (n6Bad h b a eps) ≤ ENNReal.ofReal (C * (R ^ A)⁻¹))
    (hE : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R eps : ℝ, 1 ≤ R → eps ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume d (n6Bad E b a eps) ≤ ENNReal.ofReal (C * (R ^ A)⁻¹)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R eps : ℝ, 1 ≤ R → eps ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume d (n6Bad h b a eps ∪ n6Bad E b a eps) ≤
        ENNReal.ofReal (C * (R ^ A)⁻¹) := by
  obtain ⟨c,C,hc,hC,h₁⟩ := hh
  obtain ⟨u,U,_,hU,h₂⟩ := hE
  refine ⟨max c u,C+U,hc.trans_le (le_max_left _ _),add_nonneg hC hU,?_⟩
  intro R eps hR he a ha
  have hr := zero_lt_one.trans_le hR
  have inv (v : ℝ) (hv : v ≤ max c u) : eps ≤ (R ^ v)⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le]
    exact Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hv)
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_union_le _ _).trans (add_le_add
    (h₁ R eps hR (inv c (le_max_left _ _)) a ha)
    (h₂ R eps hR (inv u (le_max_right _ _)) a ha))

end
#print axioms n6TubePair
#print axioms n6Bad_grid
#print axioms n6TubeContinuousUnion
#print axioms n6ContinuousProjective
end Q484.ChartFull
