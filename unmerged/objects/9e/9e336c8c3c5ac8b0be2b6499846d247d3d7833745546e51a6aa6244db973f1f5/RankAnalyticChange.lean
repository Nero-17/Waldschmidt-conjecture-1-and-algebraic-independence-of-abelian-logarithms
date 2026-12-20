import Q484.Height.BernardiProjectiveT
import Q484.Geometry.InverseCoordinates

namespace Q484.Height
open Filter Topology

theorem rankAnalyticChange (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {A : Type*} [Zero A] [TopologicalSpace A] (x y t : A → ℚ_[p])
    (u : ℚ_[p] → A) (w : ℚ_[p] → ℚ_[p])
    (ht : Tendsto t (𝓝 0) (𝓝 0)) (hu : Tendsto u (𝓝 0) (𝓝 0))
    (hl : ∀ᶠ a in 𝓝 0, u (t a) = a) (hr : ∀ᶠ z in 𝓝 0, t (u z) = z)
    (tx : ∀ᶠ a in 𝓝 0, t a = -(x a / y a))
    (wy : ∀ᶠ z in 𝓝 0, w z = -(y (u z))⁻¹)
    (hw : AnalyticAt ℚ_[p] w 0) (hw0 : w 0 = 0) :
    let T := fun a => bernardiProjectiveT W p (x a) (y a)
    ∃ v : ℚ_[p] → A, Tendsto T (𝓝 0) (𝓝 0) ∧ Tendsto v (𝓝 0) (𝓝 0) ∧
      (∀ᶠ a in 𝓝 0, v (T a) = a) ∧ (∀ᶠ z in 𝓝 0, T (v z) = z) := by
  intro T
  let D := fun z : ℚ_[p] => 1 + ((W.a₁ : ℚ_[p])*(-z) + (W.a₃ : ℚ_[p])*(-w z))/2
  have d0 : D 0 = 1 := by simp [D, hw0]
  have dn : D 0 ≠ 0 := d0.symm ▸ one_ne_zero
  have ad : AnalyticAt ℚ_[p] D 0 := by
    unfold D
    fun_prop (disch := norm_num)
  let F := fun z : ℚ_[p] => z / D z
  have af : AnalyticAt ℚ_[p] F 0 := by
    unfold F
    fun_prop (disch := assumption)
  have f0 : F 0 = 0 := zero_div _
  have df : HasDerivAt F 1 0 := by
    simpa [F, d0] using! (hasDerivAt_id' (0 : ℚ_[p])).div
      ad.differentiableAt.hasDerivAt dn
  have sf : HasStrictFDerivAt F (ContinuousLinearMap.id ℚ_[p] ℚ_[p]) 0 := by
    have he : fderiv ℚ_[p] F 0 = ContinuousLinearMap.id ℚ_[p] ℚ_[p] := by
      rw [df.hasFDerivAt.fderiv]
      ext
      simp
    exact he ▸ af.hasStrictFDerivAt
  obtain ⟨s,_,hs,fr,fl,hsa⟩ := Q484.Geometry.inverse_coordinates f0 sf
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by
    simpa only [hs] using (hsa af).continuousAt.tendsto
  have tf : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [f0] using af.continuousAt.tendsto
  have eq : ∀ᶠ a in 𝓝 0, T a = F (t a) := by
    filter_upwards [hl, tx, ht.eventually wy] with a ha hx hy
    rw [ha] at hy
    unfold T bernardiProjectiveT F D
    rw [hy, hx, neg_neg, neg_neg]
  refine ⟨u ∘ s, (tf.comp ht).congr' (eq.mono fun _ h => h.symm), hu.comp ts, ?_, ?_⟩
  · filter_upwards [eq, ht.eventually fl, hl] with a ha hb hc
    rw [Function.comp_apply, ha, hb, hc]
  · filter_upwards [(hu.comp ts).eventually eq, ts.eventually hr, fr] with z ha hb hc
    exact ha.trans ((congrArg F hb).trans hc)

end Q484.Height

#print axioms Q484.Height.rankAnalyticChange
