import Q484.Katz.Entry77CMBetti

namespace Q484.Katz
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine MeasureTheory Filter Topology Metric
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K}

theorem entry77_cm_local (d : CurveBetti W L)
    (f : AddMonoid.End (Point (W.baseChange L)))
    (fc : AddMonoid.End (Point ((W.baseChange L).baseChange ℂ)))
    (comm : ∀ x, fc (complexPointEmbedding W L x) = complexPointEmbedding W L (f x))
    (h : ℂ → ℂ) (lift : ∀ᶠ z in 𝓝 (0 : ℂ), d.exp (h z) = fc (d.exp z))
    (hol : AnalyticAt ℂ h 0) :
    ∀ x z, complexPointEmbedding W L x = d.exp z →
      complexPointEmbedding W L (f x) = d.exp (deriv h 0 * z) := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (lift.and hol.eventually_analyticAt)
  have hz := hb (y := 0) (by simpa using hr)
  have he (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : HasDerivAt h (deriv h 0) w := by
    let δ (y : ℂ) := h (y+w) - (h y + (h w - h 0))
    have hnear : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ ball (0 : ℂ) r ∧ y+w ∈ ball (0 : ℂ) r :=
      Filter.Eventually.and (ball_mem_nhds _ hr)
        ((show ContinuousAt (fun y : ℂ => y+w) 0 from continuousAt_id.add continuousAt_const).eventually
          (show ∀ᶠ z in 𝓝 ((0 : ℂ)+w), z ∈ ball (0 : ℂ) r from
            isOpen_ball.mem_nhds (by simpa using hw)))
    obtain ⟨s,hs,small⟩ := Metric.eventually_nhds_iff.mp hnear
    have hd : ContinuousOn (fun y => ‖δ y‖) (ball (0 : ℂ) s) := by
      intro y hy
      obtain ⟨hy₁,hy₂⟩ := small hy
      have ha : ContinuousAt (fun z : ℂ => h (z+w)) y :=
        (hb hy₂).2.continuousAt.comp (f := fun z : ℂ => z+w) (continuousAt_id.add continuousAt_const)
      have hb' : ContinuousAt (fun z : ℂ => h z + (h w - h 0)) y :=
        (hb hy₁).2.continuousAt.add continuousAt_const
      exact (ha.sub hb').norm.continuousWithinAt
    have hc : ((fun y => ‖δ y‖) '' ball (0 : ℂ) s).Countable := by
      apply ((Set.countable_range d.Λ).image (fun x => ‖x‖)).mono
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨hy₁,hy₂⟩ := small hy
      refine ⟨δ y,(d.exactness _).mp ?_,rfl⟩
      unfold δ
      rw [map_sub,map_add,map_sub,(hb hy₂).1,(hb hy₁).1,(hb hw).1,hz.1,
        map_zero,map_zero,sub_zero,map_add,map_add,sub_self]
    have h0 : (0 : ℝ) ∈ (fun y => ‖δ y‖) '' ball (0 : ℂ) s :=
      ⟨0,mem_ball_self hs,by simp [δ]⟩
    have add : (fun z => h (z+w)) =ᶠ[𝓝 (0 : ℂ)] (fun z => h z + (h w - h 0)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hs] with z hz'
      have hi := ((convex_ball (0 : ℂ) s).isPreconnected.image _ hd).Icc_subset h0
        (Set.mem_image_of_mem _ hz')
      have hm := (hc.mono hi).measure_zero volume
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hm
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hm)
    have dif := (hb hw).2.differentiableAt
    have hu := HasDerivAt.comp_add_const 0 w (show HasDerivAt h (deriv h w) (0+w) by
      simpa using dif.hasDerivAt)
    have hv := hol.differentiableAt.hasDerivAt.add_const (h w - h 0)
    rw [← hu.unique (hv.congr_of_eventuallyEq add)]
    exact dif.hasDerivAt
  have localEq (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : fc (d.exp w) = d.exp (deriv h 0 * w) := by
    have hd (y : ℂ) (hy : y ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun z => h z - deriv h 0 * z) 0 y := by
      have dh := (he y hy).sub ((hasDerivAt_id' y).const_mul (deriv h 0))
      rw [mul_one,sub_self] at dh
      exact dh
    have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (f := fun z => h z - deriv h 0 * z)
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun {y} hy => (hd y hy).deriv) hw (mem_ball_self hr)
    have e : h w = deriv h 0 * w + h 0 := by
      simpa [add_comm] using sub_eq_iff_eq_add.mp eq
    rw [← (hb hw).1,e,map_add,hz.1,map_zero,map_zero,add_zero]
  intro x z hx
  obtain ⟨n,hn⟩ := exists_nat_gt (‖z‖ / r)
  have hp : 0 < n := by exact_mod_cast lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr.le) hn
  have hm : z / (n : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball,dist_zero_right,norm_div,Complex.norm_natCast,div_lt_iff₀ (by positivity : (0 : ℝ) < n),mul_comm]
    exact (div_lt_iff₀ hr).mp hn
  have e : n • (z / (n : ℂ)) = z := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne' : (n : ℂ) ≠ 0)]
  rw [← comm,hx,← e,map_nsmul,map_nsmul,localEq _ hm,← map_nsmul,mul_smul_comm]

#print axioms entry77_cm_local
end Q484.Katz
