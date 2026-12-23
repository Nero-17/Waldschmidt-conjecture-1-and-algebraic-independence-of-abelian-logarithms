import U13ActualShortJet
import U13ActualLogStrict
import Q484.HeightComplex.RankChiShort
import Q484.Height.BernardiOddValue
import Q484.Height.BernardiSeriesUnique

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
open scoped Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

private theorem u13_scaled {F : PowerSeries K} {f : K → K}
    (hv : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → SeriesValue z F (f z))
    (h0 : coeff 0 F = 0) (h1 : coeff 1 F = 0) :
    Tendsto (fun z => f z / z^2) (𝓝[≠] 0) (𝓝 (coeff 2 F)) := by
  obtain ⟨G,hG⟩ := (X_pow_dvd_iff (n := 2) (φ := F)).mpr (by
    intro m hm
    interval_cases m <;> assumption)
  rw [mul_comm] at hG
  let g := fun z : K => if z = 0 then coeff 0 G else f z / z^2
  have hg : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z G (g z) := by
    filter_upwards [hv] with z hz
    by_cases hn : z = 0
    · subst z
      simp only [g, if_pos rfl]
      constructor
      · simpa using (hasSum_single 0 (f := fun i : ℕ => coeff i G * (0 : K)^i)
          (by intro i hi; simp [zero_pow hi]))
      · exact (hasSum_single 0 (by intro i hi; simp [zero_pow hi])).summable
    simp only [g, if_neg hn]
    apply SeriesValue.cancel_X_pow (m := 2) hn
    rw [← hG, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact hz hn
  have ht : Tendsto g (𝓝 0) (𝓝 (g 0)) := (bernardi_series_at hg).continuousAt
  have he : coeff 2 F = g 0 := by
    rw [hG]
    simpa [g] using coeff_mul_X_pow G 2 0
  rw [he]
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [g, if_neg (show z ≠ 0 from hz)]

private theorem u13_series_derivative {z a : K} {f : PowerSeries K}
    (hz : z ≠ 0) (h : SeriesValue z f a) :
    SeriesValue z (derivative f) (∑' n : ℕ, coeff n (derivative f) * z^n) := by
  have hs := ((summable_nat_add_iff 1).mpr h.2).mul_right ‖z‖⁻¹
  have hsum : Summable (fun n : ℕ => ‖coeff n (derivative f) * z^n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
    intro n
    rw [coeff_derivative,← Nat.cast_succ,norm_mul,norm_mul,norm_mul,pow_succ,norm_mul,
      mul_assoc _ _ ‖z‖⁻¹,mul_assoc ‖z^n‖,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)) (norm_nonneg _)
  exact ⟨hsum.of_norm.hasSum,hsum⟩

private theorem u13_mul_jet (F S : PowerSeries K) :
    coeff 0 (F*S) = coeff 0 F * coeff 0 S ∧
    coeff 1 (F*S) = coeff 0 F * coeff 1 S + coeff 1 F * coeff 0 S ∧
    coeff 2 (F*S) = coeff 0 F * coeff 2 S + coeff 1 F * coeff 1 S +
      coeff 2 F * coeff 0 S := by
  have h (n : ℕ) := (coeff_mul n F S).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j => coeff i F * coeff j S) (n := n))
  rw [h 0,h 1,h 2]
  norm_num [Finset.sum_range_succ]

private theorem u13_quotient (F S : PowerSeries K) (f s : K → K)
    (hf : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → SeriesValue z F (f z))
    (hs : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z S (s z))
    (h0 : coeff 0 F = 0) (h1 : coeff 1 F = 1) (h2 : coeff 2 F = 0)
    (s0 : coeff 0 S = 0) (s1 : coeff 1 S = 1) (s2 : coeff 2 S = 0) :
    (∀ᶠ z in 𝓝[≠] (0 : K), s z ≠ 0) ∧
    Tendsto (fun z => (∑' n : ℕ, coeff n (derivative F) * z^n) / f z - 1 / s z)
      (𝓝[≠] 0) (𝓝 0) := by
  let a := fun z : K => ∑' n : ℕ, coeff n (derivative F) * z^n
  have hN : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 →
      SeriesValue z (derivative F * S - F) (a z * s z - f z) := by
    filter_upwards [hf,hs] with z hz hv hn
    have b := ((u13_series_derivative hn (hz hn)).mul hv).add
      ((SeriesValue.const z (-1)).mul (hz hn))
    simpa only [a,map_neg,map_one,neg_one_mul,sub_eq_add_neg] using b
  have hD : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → SeriesValue z (F*S) (f z*s z) := by
    filter_upwards [hf,hs] with z hz hv hn
    exact (hz hn).mul hv
  obtain ⟨d0,d1,d2⟩ := u13_mul_jet F S
  obtain ⟨n0,n1,n2⟩ := u13_mul_jet (derivative F) S
  have da : coeff 0 (derivative F) = 1 := by rw [coeff_derivative]; simp [h1]
  have db : coeff 1 (derivative F) = 0 := by rw [coeff_derivative]; norm_num [h2]
  have num := u13_scaled (f := fun z => a z*s z-f z) hN
    (by rw [map_sub,n0,h0,s0,mul_zero,sub_zero]) (by simp [n1,h1,s0,s1,da])
  have den := u13_scaled (f := fun z => f z*s z) hD
    (by simp [d0,h0]) (by simp [d1,h0,s0])
  rw [map_sub,n2,h2,s2,s1,s0,db] at num
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at num
  rw [d2,h0,h1,s1,s0] at den
  simp only [zero_mul,mul_zero,one_mul,zero_add,add_zero] at den
  have nz := den.eventually_ne (one_ne_zero : (1 : K) ≠ 0)
  have both : ∀ᶠ z in 𝓝[≠] (0 : K), f z ≠ 0 ∧ s z ≠ 0 := by
    filter_upwards [nz] with z hz
    exact mul_ne_zero_iff.mp (div_ne_zero_iff.mp (show f z*s z/z^2 ≠ 0 from hz)).1
  refine ⟨both.mono fun _ h => h.2, ?_⟩
  have rat := num.div den one_ne_zero
  rw [zero_div] at rat
  apply rat.congr'
  filter_upwards [both,self_mem_nhdsWithin] with z hb hz
  have hn : z ≠ 0 := hz
  obtain ⟨hf',hs'⟩ := hb
  change (a z*s z-f z)/z^2 / (f z*s z/z^2) = a z/f z-1/s z
  field_simp
  <;> ring

private theorem u13_disc (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {R : PowerSeries K} (chart : SigmaFormalChart E R)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (c : K) :
    sigmaEven (R+C c) ∧ ∀ᶠ z : K in 𝓝 0, z ≠ 0 →
      SeriesValue z (bernardiSeries (R+C c)) (bernardiSum (R+C c) z) := by
  have even := (chart.bounds p h1 h3).1
  have even' : sigmaEven (R + C c) := by
    intro i hi
    have hn : i ≠ 0 := by obtain ⟨j,hj⟩ := hi; omega
    simp [even i hi, coeff_C, hn, Ne.symm hn]
  refine ⟨even',?_⟩
  have neg := bernardi_shift even' (-c)
  rw [map_neg,add_neg_cancel_right] at neg
  have small : ∀ᶠ z : K in 𝓝 0, (p : ℝ) * ‖-c*z^2/2‖ < 1/2 :=
    (show Continuous (fun z : K => (p : ℝ) * ‖-c*z^2/2‖) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [bernardi_disc_values p chart h1 h3,small] with z h hn hne
  have H : SeriesValue z (sigmaExp (-c)) (NormedSpace.exp (-c*z^2/2)) := by
    have habs := (sigmaExp_radius p (-c) z hn).1
    refine ⟨?_,habs⟩
    rw [← sigmaExp_tsum]
    exact habs.of_norm.hasSum
  have shifted := H.mul (h hne).2.1
  rw [← neg] at shifted
  exact ⟨shifted.1.summable.hasSum, shifted.2⟩

end

local instance u13ZetaPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem u13_actual_zeta_limit (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    let L := comap (bernardiActualPoint W p.val) (𝓝 0) ⊓ 𝓟 {A | A ≠ 0}
    let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
    let s := fun A : (W.map (Int.castRingHom ℚ)).Point =>
      -2 * (bernardiX A + (W.b₂ : ℚ)/12) /
        (2 * bernardiY A + (W.a₁ : ℚ)*bernardiX A + W.a₃)
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    (∀ᶠ A in L, q A ≠ 0 ∧ s A ≠ 0) ∧
    Tendsto (fun A => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q A) -
      1 / (s A : ℚ_[p.val])) L (𝓝 0) := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let L := comap (bernardiActualPoint W p.val) (𝓝 0) ⊓ 𝓟 {A | A ≠ 0}
  let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  let s := fun A : (W.map (Int.castRingHom ℚ)).Point =>
    -2 * (bernardiX A + (W.b₂ : ℚ)/12) /
      (2 * bernardiY A + (W.a₁ : ℚ)*bernardiX A + W.a₃)
  let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  obtain ⟨jet,hlog,actual⟩ := u13_actual_short_jet W p.val d hW
    (bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift)
  obtain ⟨U,hU,hU0,strict⟩ := u13_actual_log_strict W p hW d
  change (∀ᶠ A in L, q A ≠ 0 ∧ s A ≠ 0) ∧
    Tendsto (fun A => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q A) -
      1 / (s A : ℚ_[p.val])) L (𝓝 0)
  have pt : Tendsto (bernardiActualPoint W p.val) L (𝓝 0) :=
    tendsto_comap.mono_left inf_le_left
  have nonzero : ∀ᶠ A in L, A ≠ 0 :=
    (show ∀ᶠ A in 𝓟 {A : (W.map (Int.castRingHom ℚ)).Point | A ≠ 0}, A ≠ 0 from
      eventually_principal.mpr fun _ ha => ha).filter_mono inf_le_right
  have nq : ∀ᶠ A in L, q A ≠ 0 := by
    filter_upwards [nonzero,pt.eventually (hU.eventually_mem hU0)] with A ha hu
    have e := (strict A ha hu).2
    intro he
    change bernardiActualLog W p.val d (bernardiActualPoint W p.val A) = 0 at he
    simp [he] at e
  have tq : Tendsto q L (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlog.comp pt,nq⟩
  let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
  let chart := bernardiAnalyticBuild D
  let c := (W.b₂ : ℚ_[p.val])/12
  let S := D.t + C c * D.w
  let b := fun u => chart.t u + c * chart.w u
  have eqs : ∀ᶠ A in L, (s A : ℚ_[p.val]) = b (q A) := by
    filter_upwards [nonzero,actual.filter_mono (show L ≤ comap (bernardiActualPoint W p.val) (𝓝 0) from inf_le_left)] with A ha he
    exact (he ha).2
  have vals : ∀ᶠ u in 𝓝 (0 : ℚ_[p.val]), SeriesValue u S (b u) := by
    filter_upwards [chart.values] with u h
    exact h.1.add ((SeriesValue.const u c).mul h.2.1)
  have sj (i : ℕ) (hi : i < 5) : coeff i S = coeff i X :=
    sub_eq_zero.mp (by rw [← map_sub]; exact jet i hi)
  obtain ⟨even,hf⟩ := u13_disc p.val D
    (by simp [bernardiCurve,WeierstrassCurve.map])
    (by simp [bernardiCurve,WeierstrassCurve.map]) c
  obtain ⟨g,hg,_,cg⟩ := bernardi_series_factor even
  have norm : coeff 1 (bernardiSeries (R₀ + C c)) = 1 := by
    change coeff 1 (bernardiSeries (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C c)) = 1
    rw [hg,show 1 = Nat.succ 0 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,cg]
  obtain ⟨nb,lim⟩ := u13_quotient (bernardiSeries (R₀+C c)) S
    (bernardiSum (R₀+C c)) b hf vals (bernardi_odd_coeff even 0 ⟨0,rfl⟩) norm
      (bernardi_odd_coeff even 2 ⟨1,rfl⟩)
      (by rw [sj 0 (by decide)]; simp [coeff_X])
      (by rw [sj 1 (by decide)]; simp [coeff_X])
      (by rw [sj 2 (by decide)]; simp [coeff_X])
  constructor
  · filter_upwards [nq,eqs,tq.eventually nb] with A hn he hb
    refine ⟨hn,fun h => hb ?_⟩
    rw [← he,h,Rat.cast_zero]
  · apply (lim.comp tq).congr'
    filter_upwards [eqs,nq,(hlog.comp pt).eventually (rankChiShort W p.val d)]
      with A he hn hc
    dsimp only [Function.comp_apply]
    rw [he]
    exact congrArg (fun v => v - 1 / b (q A)) (hc hn).2.symm

end Q484.Height
