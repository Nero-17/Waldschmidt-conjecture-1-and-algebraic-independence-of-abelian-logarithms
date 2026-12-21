import JActualHeightPowerSamples
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance markedSamplePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem actualMarkedSamples (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {S : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) S) :
    letI := rankProjectiveTopology W p
    let l := bernardiActualLog W p.val d
    ∃ V : ℚ_[p.val] → bernardiFibre W p, Tendsto V (𝓝 0) (𝓝 0) ∧
      (∀ᶠ a in 𝓝 0, l (V a) = a) ∧
      ∀ {I : Type} [Finite I] (q r : I → ℚ_[p.val]),
      ∀ U ∈ 𝓝 (0 : bernardiFibre W p), ∀ᶠ m : ℕ in atTop, ∀ i,
        let a := (p.val : ℚ_[p.val]) ^ m
        V (a * q i) + V (a * r i) ∈ U ∧
        l (V (a * q i) + V (a * r i)) = a * (q i + r i) := by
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
  let V := v ∘ D₀.parameter
  have inv : ∀ᶠ a in 𝓝 0, bernardiActualLog W p.val d (V a) = a := by
    filter_upwards [ct.eventually tv,(bernardiInverseT_spec p.val D₀).2.2.2] with a h ha
    exact (congrArg (bernardiInverseT p.val D₀) h).trans ha
  have cV : Tendsto V (𝓝 0) (𝓝 0) := cv.comp ct
  intro l
  refine ⟨V,cV,inv,?_⟩
  intro I _ q r U hU
  let sample := fun i (a : ℚ_[p.val]) => (V (a * q i), V (a * r i))
  have mul (b : ℚ_[p.val]) : Tendsto (fun a : ℚ_[p.val] => a * b) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto (fun a : ℚ_[p.val] => a) (𝓝 0) (𝓝 0) from tendsto_id).mul_const b
  have pair : ∀ i, Tendsto (sample i) (𝓝 0) (𝓝 0) := fun i =>
    (cV.comp (mul (q i))).prodMk_nhds (cV.comp (mul (r i)))
  have powlim : Tendsto (fun m : ℕ => (p.val : ℚ_[p.val])^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [actualShortPowerSamples W p hW d sample pair U hU,
    ((mul (q i)).comp powlim).eventually inv, ((mul (r i)).comp powlim).eventually inv]
    with m h hq hr
  exact ⟨(h i).1, (h i).2.trans ((congrArg₂ (· + ·) hq hr).trans (mul_add _ _ _).symm)⟩
end Q484.Height

