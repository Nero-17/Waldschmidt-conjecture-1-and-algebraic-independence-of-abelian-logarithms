import U13ActualZetaLimit
import Q484.Signed.SigmaUpperLog

namespace Q484.Height
open Q484.Signed Q484.Mixed Filter Topology NormedSpace
local instance u13DiscPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

theorem u13_actual_pair_exponent_disc (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (g : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hg : NormalizedLog p.val (RingHom.id ℚ_[p.val]) g) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
    let s := fun A : (W.map (Int.castRingHom ℚ)).Point =>
      -2 * (bernardiX A + (W.b₂ : ℚ)/12) /
        (2 * bernardiY A + (W.a₁ : ℚ)*bernardiX A + W.a₃)
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let t := fun A => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q A) -
      1 / (s A : ℚ_[p.val])
    ∃ V ∈ 𝓝 (0 : bernardiFibre W p), ∀ P Q : (W.map (Int.castRingHom ℚ)).Point, P ≠ 0 → Q ≠ 0 →
      bernardiActualPoint W p.val P ∈ V → bernardiActualPoint W p.val Q ∈ V →
      q P ≠ 0 ∧ s P ≠ 0 ∧ q Q ≠ 0 ∧ s Q ≠ 0 ∧
      -t P * q Q ∈ Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius ∧
      exp (-t P * q Q) ≠ 0 ∧ bernardiUpperLog g (exp (-t P * q Q)) = -t P * q Q := by
  intro q s R₀ t
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let L := comap (bernardiActualPoint W p.val) (𝓝 0) ⊓ 𝓟 {A | A ≠ 0}
  obtain ⟨nz,lim⟩ := u13_actual_zeta_limit W p hW d
  change ∀ᶠ A in L, q A ≠ 0 ∧ s A ≠ 0 at nz
  change Tendsto t L (𝓝 0) at lim
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  obtain ⟨_,hlog,_⟩ := u13_actual_short_jet W p.val d hW
    (bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift)
  have pt : Tendsto (bernardiActualPoint W p.val) L (𝓝 0) :=
    tendsto_comap.mono_left inf_le_left
  have hq : Tendsto q L (𝓝 0) := hlog.comp pt
  let A := (W.map (Int.castRingHom ℚ)).Point
  have mix : Tendsto (fun a : A × A => -t a.1 * q a.2) (L ×ˢ L) (𝓝 0) := by
    have h := (lim.comp (tendsto_fst (g := L))).neg.mul (hq.comp (tendsto_snd (f := L)))
    rw [neg_zero, zero_mul] at h
    exact h
  have ball : ∀ᶠ u : ℚ_[p.val] in 𝓝 0,
      u ∈ Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius :=
    Metric.eball_mem_nhds _ (padic_exp_radius_pos p.val ℚ_[p.val])
  have unit : ∀ᶠ u : ℚ_[p.val] in 𝓝 0, exp u ≠ 0 :=
    (padic_exp_continuousAt p.val ℚ_[p.val]).eventually_ne (by simp)
  obtain ⟨a,ha,b,hb,pair⟩ := eventually_prod_iff.mp
    (mix.eventually (ball.and (unit.and (bernardiUpperLog_exp p.val g hg))))
  have both : ∀ᶠ P in comap (bernardiActualPoint W p.val) (𝓝 0),
      P ≠ 0 → (q P ≠ 0 ∧ s P ≠ 0) ∧ a P ∧ b P :=
    eventually_inf_principal.mp (nz.and (ha.and hb))
  obtain ⟨V,hV,sub⟩ := Filter.mem_comap.mp both
  refine ⟨V,hV,?_⟩
  intro P Q hp hq' hP hQ
  obtain ⟨⟨qp,sp⟩,ap,_⟩ := @sub P hP hp
  obtain ⟨⟨qq,sq⟩,_,bq⟩ := @sub Q hQ hq'
  exact ⟨qp,sp,qq,sq,pair ap bq⟩

#print axioms u13_actual_pair_exponent_disc
end Q484.Height
