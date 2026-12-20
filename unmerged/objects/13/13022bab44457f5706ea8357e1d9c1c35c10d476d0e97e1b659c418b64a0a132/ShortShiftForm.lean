import Q484.HeightFull.ShortForm
namespace Q484.Height
open Q484.HeightGrid PowerSeries Filter Topology WeierstrassCurve.Affine
set_option maxHeartbeats 1500000
variable {σ A x y ζ : ℂ → ℂ} {U V F B : PowerSeries ℂ}

theorem ShortSeries.plus {P Q : PowerSeries ℂ} {f g : ℂ → ℂ}
    (h : ShortSeries P f) (k : ShortSeries Q g) :
    ShortSeries (P+Q) (fun q => f q + g q) := by
  filter_upwards [h,k] with q hp hq
  simp only [hValue,map_add,add_mul] at *
  exact ⟨(hp.1.of_norm.add hq.1.of_norm).norm,by rw [hp.1.of_norm.tsum_add hq.1.of_norm,hp.2,hq.2]⟩

theorem shortShiftForm (d : SlopeDisc σ A x y ζ ⊤)
    (W : WeierstrassCurve.Affine ℂ)
    (u : ℂ →+ W.Point)
    (aff : ∀ t, σ t ≠ 0 → ∃ he, u t = Point.some (x t) (y t/2) he)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (z : ℂ) (sz : σ z ≠ 0)
    (hu : ShortSeries U (fun q => x (z+q)))
    (hv : ShortSeries V (fun q => y (z+q)))
    (hf : ShortSeries F (fun q => q^2*x q))
    (hb : ShortSeries B (fun q => q^3*y q)) :
    (X^2*C (x z)-F)^2*(X^2*(U+C (x z))+F) = (X^3*C (y z)-B)^2*C (1/4) ∧
    (X^2*C (x z)-F)*X*(V+C (y z))=(X^3*C (y z)-B)*(C (x z)-U) := by
  have tp : Tendsto (fun q : ℂ => z+q) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => z) (𝓝 0) (𝓝 z)).add
      (tendsto_id : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0))
  have h := tp.eventually ((d.ds z trivial sz).continuousAt.eventually_ne sz)
  have law : ∀ᶠ q in 𝓝[≠] (0:ℂ),
      (x z-x q)^2*(x (z+q)+x z+x q)=(y z-y q)^2/4 ∧
      (x z-x q)*(y (z+q)+y z)=(y z-y q)*(x z-x (z+q)) := by
    filter_upwards [short_regular d z sz,h.filter_mono nhdsWithin_le_nhds] with q hq hs
    obtain ⟨_,ez⟩ := aff z sz
    obtain ⟨_,eq⟩ := aff q hq.1
    obtain ⟨_,es⟩ := aff _ hs
    have hn : ¬(x z=x q ∧ y z/2=W.negY (x q) (y q/2)) := fun e => hq.2 e.1
    rw [map_add,ez,eq,Point.add_some hn,Point.some.injEq] at es
    obtain ⟨ex,ey⟩ := es
    rw [addY,negY,negAddY,ex,h1,h3,slope_of_X_ne hq.2] at ey
    rw [addX,h1,h2,slope_of_X_ne hq.2] at ex
    have ne := sub_ne_zero.mpr hq.2
    constructor
    · rw [← ex]; field_simp; ring
    · field_simp at ey
      linear_combination -ey
  have dx := ((ShortSeries.X_pow 2).mul (ShortSeries.const (x z))).sub hf
  have dy := ((ShortSeries.X_pow 3).mul (ShortSeries.const (y z))).sub hb
  constructor
  · rw [sq,sq (X^3*C (y z)-B)]
    apply ((dx.mul dx).mul (((ShortSeries.X_pow 2).mul (hu.plus (ShortSeries.const (x z)))).plus hf)).eq
      ((dy.mul dy).mul (ShortSeries.const (1/4)))
    filter_upwards [law] with q hq
    linear_combination q^6*hq.1
  · apply ((dx.mul ShortSeries.variableX).mul (hv.plus (ShortSeries.const (y z)))).eq
      (dy.mul ((ShortSeries.const (x z)).sub hu))
    filter_upwards [law] with q hq
    linear_combination q^3*hq.2

#print axioms shortShiftForm
end Q484.Height
