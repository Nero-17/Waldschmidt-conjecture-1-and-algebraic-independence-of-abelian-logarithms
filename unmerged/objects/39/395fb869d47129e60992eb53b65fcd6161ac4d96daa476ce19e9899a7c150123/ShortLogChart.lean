import Q484.Signed.SigmaGermPoint
import Q484.Height.BernardiActualLog
import Q484.Height.BernardiSumMap
import Q484.Height.BernardiDiscModel

namespace Q484.Height
open Q484.Signed Filter Topology PowerSeries
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500

theorem short_log_pull {G M K : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup M] [NontriviallyNormedField K]
    (f : G →+ M) (l : G → K) (e : K → M)
    (hl : Tendsto l (𝓝 0) (𝓝 0))
    (he : ∀ᶠ z : K × K in 𝓝 0, e (z.1 + z.2) = e z.1 + e z.2)
    (hi : ∃ s ∈ 𝓝 (0 : K), Set.InjOn e s)
    (hf : ∀ᶠ x in 𝓝 0, e (l x) = f x) :
    ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2 := by
  obtain ⟨s,hs,inj⟩ := hi
  have h₁ : Tendsto (fun z : G × G => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h₂ : Tendsto (fun z : G × G => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have h₃ : Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 0) := by simpa using h₁.add h₂
  have pair : Tendsto (fun z : G × G => (l z.1,l z.2)) (𝓝 0) (𝓝 0) :=
    (hl.comp h₁).prodMk_nhds (hl.comp h₂)
  have sum : Tendsto (fun z : G × G => l z.1 + l z.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add,Function.comp_def] using (hl.comp h₁).add (hl.comp h₂)
  filter_upwards [pair.eventually he,h₁.eventually hf,h₂.eventually hf,h₃.eventually hf,
    (hl.comp h₃) hs,sum hs] with z he' hx hy hz ha hb
  refine inj ha hb ?_
  change e (l (z.1 + z.2)) = e (l z.1 + l z.2)
  change e (l z.1 + l z.2) = e (l z.1) + e (l z.2) at he'
  exact hz.trans ((map_add f _ _).trans ((congrArg₂ (· + ·) hx.symm hy.symm).trans he'.symm))

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [NormedAlgebra ℚ_[p] K]

private theorem short_value {v : PowerSeries ℚ} {x a : ℚ_[p]}
    (h : SeriesValue x (PowerSeries.map (algebraMap ℚ ℚ_[p]) v) a) :
    SeriesValue (algebraMap ℚ_[p] K x) (PowerSeries.map (algebraMap ℚ K) v)
      (algebraMap ℚ_[p] K a) := by
  have eq : PowerSeries.map (algebraMap ℚ_[p] K) (PowerSeries.map (algebraMap ℚ ℚ_[p]) v) =
      PowerSeries.map (algebraMap ℚ K) v := by
    ext n
    simp [coeff_map, map_ratCast]
  rw [← eq]
  exact bernardi_series_value_map K h

theorem short_log_chart (hW : W.Δ ≠ 0) {P : PowerSeries ℚ}
    (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    (origin : BernardiOrigin W p)
    (f : (W.map (Int.castRingHom ℚ_[p])).Point →+
      ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point)
    (mapPt : ∀ {x y : ℚ_[p]} (h : (W.map (Int.castRingHom ℚ_[p])).Nonsingular x y),
      ∃ h' : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Nonsingular
        (algebraMap ℚ_[p] K x) (algebraMap ℚ_[p] K (y + ((W.a₁ : ℚ_[p])*x + W.a₃)/2)),
        f (.some x y h) = .some _ _ h')
    (coord : ∀ᶠ A in 𝓝 0, A ≠ 0 →
      let b := bernardiActualY W p A + ((W.a₁ : ℚ_[p])*bernardiActualX W p A + W.a₃)/2
      let a := bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
      a.t (bernardiActualLog W p d A)*b = -bernardiActualX W p A ∧
      a.w (bernardiActualLog W p d A)*b = -1) :
    ∀ᶠ A in 𝓝 0, (bernardiChartMap (algebraMap ℚ K) d).germPoint
      (algebraMap ℚ_[p] K (bernardiActualLog W p d A)) = f A := by
  let D := bernardiChartMap (algebraMap ℚ K) d
  let a := bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
  let l := bernardiActualLog W p d
  let j := algebraMap ℚ_[p] K
  letI := bernardi_curve_elliptic W hW K
  have h1 : ((bernardiCurve W).map (algebraMap ℚ K)).a₁ = 0 := map_zero _
  have h3 : ((bernardiCurve W).map (algebraMap ℚ K)).a₃ = 0 := map_zero _
  have hl := (bernardi_actual_log W p d origin).1
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa [j] using (continuous_algebraMap ℚ_[p] K).tendsto 0
  filter_upwards [coord,hl.eventually a.values,(hj.comp hl).eventually
    (D.germPoint_eventually p h1 h3)] with A hc hv hg
  by_cases ha : A = 0
  · subst A
    have hz : l 0 = 0 := by
      change bernardiInverseT p _ (bernardiProjectiveT W p 0 0) = 0
      simp [bernardiProjectiveT,(bernardiInverseT_spec p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)).2.1]
    change D.germPoint (j (l 0)) = f 0
    rw [hz,map_zero,D.germPoint_zero,map_zero]
  let b := bernardiActualY W p A + ((W.a₁ : ℚ_[p])*bernardiActualX W p A + W.a₃)/2
  obtain ⟨tx,wy⟩ := hc ha
  change a.t (l A) * b = -bernardiActualX W p A at tx
  change a.w (l A) * b = -1 at wy
  have nb : b ≠ 0 := by intro e; simp [e] at wy
  have nz : l A ≠ 0 := by intro e; simp [e,a.zero_w] at wy
  have nw : a.w (l A) ≠ 0 := by intro e; simp [e] at wy
  have hx : a.t (l A) / a.w (l A) = bernardiActualX W p A := by
    rw [(eq_div_iff nb).mpr tx,(eq_div_iff nb).mpr wy]
    field_simp
  have hy : -1 / a.w (l A) = b := by rw [(eq_div_iff nb).mpr wy]; field_simp
  apply SigmaFormalChart.atPoint_unique (hg ((map_ne_zero_iff j j.injective).mpr nz))
  refine ⟨j (a.t (l A)),j (a.w (l A)),short_value p K (v := d.t) hv.1,
    short_value p K (v := d.w) hv.2.1, (map_ne_zero_iff j j.injective).mpr nw,?_⟩
  rw [← map_div₀,hx,← map_one j,← map_neg,← map_div₀,hy]
  cases A with
  | zero => exact (ha rfl).elim
  | some x y h => exact mapPt h

#print axioms short_log_pull
#print axioms short_log_chart
end Q484.Height

