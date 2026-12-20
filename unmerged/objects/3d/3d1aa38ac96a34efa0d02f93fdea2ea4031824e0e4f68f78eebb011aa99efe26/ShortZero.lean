import Q484.Unnumbered20.ShortAddition
import Q484.HeightFull.RankStandardParam
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance shortZeroPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem short_zero_pull {G M K L : Type} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup M] [NontriviallyNormedField K] [NontriviallyNormedField L]
    (f : G →+ M) (inj : Function.Injective f) (l : G → K) (v : K → G)
    (j : K →+* L) (e : L → M)
    (hl : Tendsto l (𝓝 0) (𝓝 0)) (hv : Tendsto v (𝓝 0) (𝓝 0))
    (hj : Tendsto j (𝓝 0) (𝓝 0))
    (inv : ∀ᶠ x in 𝓝 0, l (v x) = x)
    (he : ∀ᶠ z : L × L in 𝓝 0, e (z.1 + z.2) = e z.1 + e z.2)
    (hf : ∀ᶠ x in 𝓝 0, e (j (l x)) = f x) :
    ContinuousAt (fun z : G × G => z.1 + z.2) 0 ∧
    ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2 := by
  have h₁ : Tendsto (fun z : G × G => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h₂ : Tendsto (fun z : G × G => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have pair : Tendsto (fun z : G × G => (j (l z.1),j (l z.2))) (𝓝 0) (𝓝 0) :=
    ((hj.comp hl).comp h₁).prodMk_nhds ((hj.comp hl).comp h₂)
  have sum : Tendsto (fun z : G × G => l z.1 + l z.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add,Function.comp_def] using (hl.comp h₁).add (hl.comp h₂)
  have eq : ∀ᶠ z : G × G in 𝓝 0, v (l z.1 + l z.2) = z.1 + z.2 := by
    filter_upwards [pair.eventually he,h₁.eventually hf,h₂.eventually hf,
      sum.eventually inv,(hv.comp sum).eventually hf] with z he' hx hy hsub hz
    apply inj
    change e (j (l (v (l z.1 + l z.2)))) = f (v (l z.1 + l z.2)) at hz
    change l (v (l z.1 + l z.2)) = l z.1 + l z.2 at hsub
    rw [← hz,hsub,map_add,map_add]
    exact he'.trans (congrArg₂ (· + ·) hx hy)
  constructor
  · change Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 ((0 : G)+0))
    rw [zero_add]
    exact (hv.comp sum).congr' eq
  · filter_upwards [eq,sum.eventually inv] with z hz h
    rw [← hz]
    exact h

theorem rankShortZeroLaw (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {S : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) S) :
    letI := rankProjectiveTopology W p
    let l := bernardiActualLog W p.val d
    ContinuousAt (fun z : bernardiFibre W p × bernardiFibre W p => z.1 + z.2) 0 ∧
    ∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0, l (z.1+z.2) = l z.1 + l z.2 := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,lift⟩ := rankAnalyticLift W (fun _ => rfl) p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz lift
  obtain ⟨u,w,hu,ut,tu,wy,hw,hw0⟩ := rankStandardParam W p hW (fun _ => rfl)
  let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
  have ht : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using origin.2.1.neg
  obtain ⟨v,_,cv,_,tv⟩ := rankAnalyticChange W p.val (bernardiActualX W p.val)
    (bernardiActualY W p.val) t u w ht hu ut tu (Eventually.of_forall fun _ => rfl) wy hw hw0
  let D₀ := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
  have ct : Tendsto D₀.parameter (𝓝 0) (𝓝 0) := by
    have h := (D₀.inverse p.val).1.continuousAt.tendsto
    rw [(D₀.inverse p.val).2.2.1] at h
    exact h
  have inv : ∀ᶠ a in 𝓝 0, bernardiActualLog W p.val d (v (D₀.parameter a)) = a := by
    filter_upwards [ct.eventually tv,(bernardiInverseT_spec p.val D₀).2.2.2] with a h ha
    exact (congrArg (bernardiInverseT p.val D₀) h).trans ha
  let j := algebraMap ℚ_[p.val] ℂ_[p.val]
  let D := bernardiChartMap (algebraMap ℚ ℂ_[p.val]) d
  letI := bernardi_curve_elliptic W hW ℂ_[p.val]
  have h1 : ((bernardiCurve W).map (algebraMap ℚ ℂ_[p.val])).a₁ = 0 := map_zero _
  have h3 : ((bernardiCurve W).map (algebraMap ℚ ℂ_[p.val])).a₃ = 0 := map_zero _
  have add := short_perturb_add D.germPoint D.germPoint_zero (short_ray_add p.val h1 h3 D)
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by
    simpa [j] using (continuous_algebraMap ℚ_[p.val] ℂ_[p.val]).tendsto 0
  have chart := short_log_chart W p.val ℂ_[p.val] hW d origin
    (shortActualHom W p.val hW ℂ_[p.val]) (fun h => shortActualHom_some W p.val hW ℂ_[p.val] h)
    (short_actual_inverse W p.val d origin)
  exact short_zero_pull _ (shortActualHom_injective W p.val hW ℂ_[p.val])
    (bernardiActualLog W p.val d) (v ∘ D₀.parameter) j D.germPoint
    (bernardi_actual_log W p.val d origin).1 (cv.comp ct) hj inv add chart

theorem rankShortContinuousAtZero (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) :
    letI := rankProjectiveTopology W p
    ContinuousAt (fun z : bernardiFibre W p × bernardiFibre W p => z.1 + z.2) 0 := by
  obtain ⟨_,⟨d⟩⟩ := bernardi_chart_exists W
  exact (rankShortZeroLaw W p hW d).1

theorem rankShortAdditionPure : rankShortAdditionSource := by
  intro W p hW S d
  exact (rankShortZeroLaw W p hW d).2

theorem rankLongPure : rankLongSource :=
  rankLongFromShortAtZero rankShortContinuousAtZero rankShortAdditionPure

#print axioms rankLongPure
#print axioms rankShortContinuousAtZero
#print axioms rankShortAdditionPure
end Q484.Height
