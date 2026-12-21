import JMHeightQuadratic
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter
open scoped CategoryTheory.MonObj Topology
namespace Q484.AddChange
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem segre_limit_of_error (H : ℕ → ℝ) (r C : ℝ)
    (err : ∀ m : ℕ, |H m - (m : ℝ)^2 * r| ≤ 2*C) :
    Tendsto (fun m : ℕ => H m / (m : ℝ)^2) atTop (𝓝 r) := by
  have lim : Tendsto (fun m : ℕ => 2*C / (m : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        change (n : ℝ) ≤ (n : ℝ)^2
        nlinarith)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)]
    with m hm hm0
  have pos : 0 < (m : ℝ)^2 := by positivity
  have eq : H m / (m : ℝ)^2 - r = (H m - (m : ℝ)^2 * r) / (m : ℝ)^2 := by
    rw [sub_div, mul_div_cancel_left₀ _ pos.ne']
  rw [Real.dist_eq, eq, abs_div, abs_of_pos pos]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (err m) pos.le) hm

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
def segreHeightValue (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (r : ℝ) : Prop :=
  ∃ (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
    (w : Fin n × Fin n → T), w (a,b) = 1 ∧
    (∀ i j, T.val (w (i,j)) = pivotRatios e a z ha i * pivotRatios e b (-z) hb j) ∧
    r = Height.logHeight w / Module.finrank ℚ T

theorem silverman_segre_limit (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (q : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (bound : silvermanWitnessBound (A := A) e h C)
    (z : A.pointsOver (AlgebraicClosure K)) :
    ∃ H : ℕ → ℝ, (∀ m : ℕ, segreHeightValue (A := A) e (m • z) (H m)) ∧
      (∀ m : ℕ, |H m - (m : ℝ)^2 * (h z + h (-z))| ≤ 2*C) ∧
      ∀ r : ℝ, Tendsto (fun m : ℕ => H m / (m : ℝ)^2) atTop (𝓝 r) ↔
        r = h z + h (-z) := by
  obtain ⟨mult,_,points⟩ := silverman_segre_bound (A := A) e h C q bound
  have witnesses (m : ℕ) : ∃ r, segreHeightValue (A := A) e (m • z) r ∧
      |r - (m : ℝ)^2 * (h z + h (-z))| ≤ 2*C := by
    obtain ⟨a,b,ha,hb,T,nf,w,hw,coords,err⟩ := points (m • z)
    rw [← mult m z]
    exact ⟨_,⟨a,b,ha,hb,T,nf,w,hw,coords,rfl⟩,err⟩
  choose H hH using witnesses
  have err := fun m => (hH m).2
  refine ⟨H, fun m => (hH m).1, err, ?_⟩
  intro r
  have lim := segre_limit_of_error H _ _ err
  exact ⟨fun hr => tendsto_nhds_unique hr lim, fun hr => hr.symm ▸ lim⟩

#print axioms silverman_segre_limit
end Q484.AddChange
