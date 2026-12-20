import Q484.HeightFull.ShortSeries
import Q484.HeightFull.ShortFrame

namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightGrid
variable {σ A₀ x y ζ s : ℂ → ℂ} {T U R S A B : PowerSeries ℂ}
set_option maxHeartbeats 1800000

theorem short_regular (d : SlopeDisc σ A₀ x y ζ ⊤) (z : ℂ) (sz : σ z ≠ 0) :
    ∀ᶠ q : ℂ in 𝓝[≠] 0, σ q ≠ 0 ∧ x z ≠ x q := by
  have h := (hasDerivAt_iff_tendsto_slope.mp d.one).eventually_ne one_ne_zero
  have cont := (d.ds z trivial sz).continuousAt
  have tp : Tendsto (fun q : ℂ => z+q) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => z) (𝓝 0) (𝓝 z)).add
      (tendsto_id : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0))
  have tm : Tendsto (fun q : ℂ => z-q) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => z) (𝓝 0) (𝓝 z)).sub
      (tendsto_id : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0))
  have h₁ := tp.eventually (cont.eventually_ne sz)
  have h₂ := tm.eventually (cont.eventually_ne sz)
  filter_upwards [h,h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds]
    with q hq hplus hminus
  have sq : σ q ≠ 0 := by
    intro e
    apply hq
    simp [slope_def_field,d.zero,e]
  refine ⟨sq,fun e => ?_⟩
  apply mul_ne_zero hplus hminus
  rw [d.diff z trivial q trivial,d.coord z trivial sz,d.coord q trivial sq,e]
  ring

theorem short_chord_form (d : SlopeDisc σ A₀ x y ζ ⊤)
    (simple : ∀ z, σ z = 0 → deriv σ z ≠ 0)
    (z v t a : ℂ) (sz : σ z ≠ 0) (sv : σ v ≠ 0) (sr : σ (z+v) ≠ 0)
    (ht : ShortSeries T (fun q => shortFrame σ (s q) q z t))
    (hu : ShortSeries U (fun q => shortFrame σ (s q) q v a))
    (hr : ShortSeries R (fun q => shortFrame σ (s q) q (z+v) (t+a)))
    (hs : ShortSeries S (fun q => s q / q))
    (ha : ShortSeries A (fun q => q^2 * x q))
    (hb : ShortSeries B (fun q => q^3 * y q)) :
    C 2 * (X^2*C (x (z+v)) - A) * (T*U) =
      S * (B - X^3*C (y (z+v)) - C (2*coverSlope x y z v)*X*(X^2*C (x (z+v)) - A)) * R := by
  have hd := ((ShortSeries.X_pow 2).mul (ShortSeries.const (x (z+v)))).sub ha
  apply (((ShortSeries.const 2).mul hd).mul (ht.mul hu)).eq
    ((hs.mul ((hb.sub ((ShortSeries.X_pow 3).mul (ShortSeries.const (y (z+v))))).sub
      (((ShortSeries.const (2*coverSlope x y z v)).mul ShortSeries.variableX).mul hd))).mul hr)
  filter_upwards [short_regular d (z+v) sr,self_mem_nhdsWithin] with q hq hn
  change q ≠ 0 at hn
  rw [shortFrame_chord d simple _ _ _ _ _ _ sz sv hq.1 sr hq.2]
  have ne := sub_ne_zero.mpr hq.2
  field_simp
  ring

theorem short_opposite_form (d : SlopeDisc σ A₀ x y ζ ⊤)
    (z t : ℂ) (sz : σ z ≠ 0)
    (ht : ShortSeries T (fun q => shortFrame σ (s q) q z t))
    (hu : ShortSeries U (fun q => shortFrame σ (s q) q (-z) (-t)))
    (hs : ShortSeries S (fun q => s q / q))
    (ha : ShortSeries A (fun q => q^2 * x q)) :
    T*U = S*S*(A-X^2*C (x z)) := by
  apply (ht.mul hu).eq ((hs.mul hs).mul (ha.sub ((ShortSeries.X_pow 2).mul (ShortSeries.const (x z)))))
  filter_upwards [short_regular d z sz,self_mem_nhdsWithin] with q hq hn
  change q ≠ 0 at hn
  rw [shortFrame_opposite d _ _ _ _ sz hq.1]
  field_simp <;> ring

#print axioms short_chord_form
#print axioms short_opposite_form
end Q484.Height
