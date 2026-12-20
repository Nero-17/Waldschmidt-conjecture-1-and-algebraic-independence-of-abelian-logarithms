import Q484.HeightFull.ShortShiftForm
import Q484.HeightFull.HJetComplexInitial
namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk Filter Topology PowerSeries WeierstrassCurve.Affine
set_option maxHeartbeats 1500000
theorem shortJetTaylor {K : Type} [NormedField K] (f : K →+* ℂ)
    {z : ℂ} {g : ℂ → ℂ} {a : ℕ → K}
    (hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w)
    (he : ∀ n, f (a n) = iteratedDeriv n g z) :
    ShortSeries (PowerSeries.map f (PowerSeries.mk fun n => a n / n.factorial))
      (fun q => g (z+q)) := by
  obtain ⟨r,hr,hrd⟩ := Metric.eventually_nhds_iff_ball.mp hd
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with q hq
  have hq' : z + q ∈ Metric.ball z r := by simpa [Metric.mem_ball,dist_eq_norm] using hq
  have h := Complex.hasSum_taylorSeries_on_ball
    (show DifferentiableOn ℂ g (Metric.ball z r) from
      fun w hw => (hrd w hw).differentiableWithinAt) hq'
  have ht : HasSum (fun n => coeff n (PowerSeries.map f (PowerSeries.mk fun n => a n / n.factorial)) * q^n) (g (z+q)) := by
    simpa only [coeff_map,coeff_mk,map_mul,map_inv₀,map_div₀,map_natCast,he,add_sub_cancel_left,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  exact ⟨ht.summable.norm,ht.tsum_eq⟩
theorem shortInitialShift (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    {z : ℂ} (t : ℂ) (hs : S z ≠ 0)
    {K : Type} [NormedField K] [CharZero K] (f : K →+* ℂ)
    (F : PowerSeries K)
    (hf : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q))
    (x y b g₂ : K)
    (hg : f g₂ = Λ.g₂)
    (hx : f x = Λ.weierstrassP z) (hy : f y = Λ.derivWeierstrassP z)
    (hb : f b = t - ζ z)
    (W : WeierstrassCurve.Affine ℂ)
    (u : ℂ →+ W.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = Point.some (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    let U := PowerSeries.map f (PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial)
    let V := PowerSeries.map f (PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial)
    let B := PowerSeries.map f (C (-2)*ySeries F)
    let G := PowerSeries.map f F
    (X^2*C (f x)-G)^2*(X^2*(U+C (f x))+G) = (X^3*C (f y)-B)^2*C (1/4) ∧
    (X^2*C (f x)-G)*X*(V+C (f y))=(X^3*C (f y)-B)*(C (f x)-U) := by
  intro U V B G
  have ne := (d.ds z trivial hs).continuousAt.eventually_ne hs
  have dx := ne.mono fun w hw => d.dx w trivial hw
  have dy := ne.mono fun w hw => d.dy_cubic simple (g₃ := Λ.g₃)
    (fun u hu => Λ.derivWeierstrassP_sq u (fun h => hu (zero u h))) hw
  have jet := HJet.complex_local t dx dy (ne.mono dz)
  rw [← hg] at jet
  obtain ⟨j,hx0,hy0,hb0⟩ := initial_spec x y b g₂
  have eq := (j.transport f).uniq jet (by simp [hx0,hx]) (by simp [hy0,hy]) (by simp [hb0,hb])
  have hu : ShortSeries U (fun q => Λ.weierstrassP (z+q)) :=
    shortJetTaylor f (dx.mono fun _ hw => hw.differentiableAt) (fun n => (eq n).1)
  have hv : ShortSeries V (fun q => Λ.derivWeierstrassP (z+q)) :=
    shortJetTaylor f (dy.mono fun _ hw => hw.differentiableAt) (fun n => (eq n).2.1)
  have hB : ShortSeries B (fun q => q^3 * Λ.derivWeierstrassP q) := by
    unfold B
    rw [map_mul,map_C,map_neg,map_ofNat,series_y_map]
    exact (short_actual_series d ((short_sigma_near d).mono dz) hf).1
  rw [hx,hy]
  exact shortShiftForm d W u aff h1 h2 h3 z hs hu hv hf hB
#print axioms shortInitialShift
end Q484.Height


