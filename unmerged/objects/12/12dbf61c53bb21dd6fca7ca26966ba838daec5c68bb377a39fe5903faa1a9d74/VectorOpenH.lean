import Q484.HeightFull.VectorChordAnalytic

namespace Q484.HeightFull
open Q484.HeightGrid Filter Topology

theorem vectorOpenH {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0) (a₄ a₆ : ℂ) :
    ∃ s w h : ℂ → ℂ, AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ h 0 ∧
      s 0 = 0 ∧ w 0 = 0 ∧ h 0 = 1 ∧
      (∀ z, h z = 1 - a₄*s z*w z - a₆*w z^2) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y z ≠ 0 ∧ s z = -2*X z/Y z ∧ w z = -2/Y z ∧
        h z = 1 - a₄*(-2*X z/Y z)*(-2/Y z) - a₆*(-2/Y z)^2 ∧ h z ≠ 0 := by
  obtain ⟨x,y,hx,hy,x₀,y₀,ev⟩ := vectorChordInfinity d simple
  let s := fun z => -2*x z
  let w := fun z => -2*y z
  let h := fun z => 1 - a₄*s z*w z - a₆*w z^2
  have hs : AnalyticAt ℂ s 0 := analyticAt_const.mul hx
  have hw : AnalyticAt ℂ w 0 := analyticAt_const.mul hy
  have hh : AnalyticAt ℂ h 0 :=
    (analyticAt_const.sub ((analyticAt_const.mul hs).mul hw)).sub (analyticAt_const.mul (hw.pow 2))
  have h₀ : h 0 = 1 := by simp [h,w,y₀]
  have hn := hh.continuousAt.eventually_ne (show h 0 ≠ 0 by rw [h₀]; exact one_ne_zero)
  refine ⟨s,w,h,hs,hw,hh,by simp [s,x₀],by simp [w,y₀],h₀,fun _ => rfl,hn,?_⟩
  filter_upwards [ev,hn.filter_mono nhdsWithin_le_nhds] with z hz nz
  obtain ⟨ny,ex,ey⟩ := hz
  have es : s z = -2*X z/Y z := by rw [show s z = -2*x z from rfl,ex,← mul_div_assoc]
  have ew : w z = -2/Y z := by rw [show w z = -2*y z from rfl,ey,← mul_div_assoc,mul_one]
  exact ⟨ny,es,ew,by unfold h; rw [es,ew],nz⟩

theorem vectorOpenH_ne {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0) (a₄ a₆ : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y z ≠ 0 ∧
      1 - a₄*(-2*X z/Y z)*(-2/Y z) - a₆*(-2/Y z)^2 ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ev⟩ := vectorOpenH d simple a₄ a₆
  filter_upwards [ev] with z hz
  obtain ⟨ny,_,_,eq,nz⟩ := hz
  exact ⟨ny,eq ▸ nz⟩

#print axioms vectorOpenH_ne
end Q484.HeightFull
