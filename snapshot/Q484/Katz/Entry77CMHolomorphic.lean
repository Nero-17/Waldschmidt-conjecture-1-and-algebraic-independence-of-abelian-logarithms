import Q484.Katz.Entry77CMBetti
import Q484.JointCrystal.Entry75ComplexLift

namespace Q484.Katz
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine MeasureTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K}

theorem entry77_cm_holomorphic (d : CurveBetti W L)
    (f : AddMonoid.End (Point (W.baseChange L)))
    (fc : AddMonoid.End (Point ((W.baseChange L).baseChange ℂ)))
    (comm : ∀ x, fc (complexPointEmbedding W L x) = complexPointEmbedding W L (f x))
    (h : ℂ → ℂ) (lift : ∀ z, d.exp (h z) = fc (d.exp z)) (hol : Differentiable ℂ h) :
    ∀ x z, complexPointEmbedding W L x = d.exp z →
      complexPointEmbedding W L (f x) = d.exp (deriv h 0 * z) := by
  have add (w z : ℂ) : h (z+w) = h z + (h w - h 0) := by
    let δ (y : ℂ) := h (y+w) - (h y + (h w - h 0))
    have hd : Continuous (fun y => ‖δ y‖) :=
      ((hol.continuous.comp (continuous_id.add continuous_const)).sub
        (hol.continuous.add continuous_const)).norm
    have hc : (Set.range fun y => ‖δ y‖).Countable := by
      apply ((Set.countable_range d.Λ).image (fun x => ‖x‖)).mono
      rintro _ ⟨y,rfl⟩
      refine ⟨δ y,(d.exactness _).mp ?_,rfl⟩
      simp [δ,map_sub,map_add,lift]
    have h0 : (0 : ℝ) ∈ Set.range fun y => ‖δ y‖ := ⟨0,by simp [δ]⟩
    have hi := (isPreconnected_range hd).Icc_subset h0 (Set.mem_range_self z)
    have hm := (hc.mono hi).measure_zero volume
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hm)
  have he (w : ℂ) : HasDerivAt h (deriv h 0) w := by
    have hw := HasDerivAt.comp_add_const 0 w (show HasDerivAt h (deriv h w) (0+w) by
      simpa using (hol w).hasDerivAt)
    have hu := ((hol 0).hasDerivAt.add_const (h w - h 0))
    rw [show (fun z => h (z+w)) = (fun z => h z + (h w - h 0)) from funext (add w)] at hw
    rw [← hw.unique hu]
    exact (hol w).hasDerivAt
  have hf := entry75ComplexLift d.exp fc (deriv h 0) (fun z => h z - h 0)
    (sub_self _) (fun z => by rw [map_sub,lift,lift,map_zero,map_zero,sub_zero]; rfl)
    (fun z => (he z).sub_const _)
  intro x z hx
  rw [← comm,hx,hf]
  rfl

#print axioms entry77_cm_holomorphic
end Q484.Katz
