import U13ActualLogStrict
import Q484.Height.BernardiDisc
import Q484.Signed.SigmaPadicDisc

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed
local instance u13ShiftPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem shiftedSigmaDisc13 (p : ℕ) [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {R : PowerSeries ℚ_[p]}
    (D : SigmaFormalChart E R) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (c : ℚ_[p]) :
    ∀ᶠ q : ℚ_[p] in 𝓝 0, q ≠ 0 →
      SeriesValue q (bernardiSeries (R + C c)) (bernardiSum (R + C c) q) ∧
      ‖bernardiSum (R + C c) q - q‖ < ‖q‖ ∧ bernardiSum (R + C c) q ≠ 0 := by
  obtain ⟨ev,A,B,_,hb,bound⟩ := D.bounds p h1 h3
  have unchanged (n : ℕ) (hn : n ≠ 0) : coeff n (R + C c) = coeff n R := by
    simp [coeff_C,hn,Ne.symm hn]
  have even : sigmaEven (R + C c) := by
    intro n hn
    have nz : n ≠ 0 := by obtain ⟨j,hj⟩ := hn; omega
    exact (unchanged n nz).trans (ev n hn)
  let A' := max A ‖coeff 0 (R + C c)‖
  have shifted (n : ℕ) : ‖coeff n (R + C c)‖ ≤ A' * B ^ n := by
    by_cases hn : n = 0
    · rw [hn,pow_zero,mul_one]
      exact le_max_right _ _
    rw [unchanged n hn]
    exact (bound n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hb.le n))
  filter_upwards [bernardi_local p even shifted] with q h
  intro hq
  obtain ⟨s,hs,tail⟩ := h hq
  have e : bernardiSum (R + C c) q = s := hs.1.tsum_eq
  rw [e]
  exact ⟨hs,tail,fun hzero => by simp [hzero] at tail⟩

theorem u13_actual_shift_sigma_strict (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
    let σ := bernardiSum F
    ∃ U : Set (bernardiFibre W p), IsOpen U ∧ 0 ∈ U ∧
      ∀ A : (W.map (Int.castRingHom ℚ)).Point, A ≠ 0 →
        bernardiActualPoint W p.val A ∈ U →
        let t := -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
        let q := bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
        t ≠ 0 ∧ ‖q - t‖ < ‖t‖ ∧ q ≠ 0 ∧
          SeriesValue q (bernardiSeries F) (σ q) ∧ ‖σ q - q‖ < ‖q‖ ∧ σ q ≠ 0 := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
  have disc := shiftedSigmaDisc13 p.val D
    (by simp [bernardiCurve,WeierstrassCurve.map])
    (by simp [bernardiCurve,WeierstrassCurve.map]) ((W.b₂ : ℚ_[p.val]) / 12)
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  have lim := (bernardi_actual_log W p.val d
    (bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift)).1
  obtain ⟨V,hV,op,zero⟩ := mem_nhds_iff.mp (lim.eventually disc)
  obtain ⟨U,ou,zu,strict⟩ := u13_actual_log_strict W p hW d
  refine ⟨U ∩ V,ou.inter op,⟨zu,zero⟩,?_⟩
  intro A ha hA t q
  obtain ⟨ht,diff⟩ := strict A ha hA.1
  have nq : q ≠ 0 := by
    intro e
    change ‖q - t‖ < ‖t‖ at diff
    simp [e] at diff
  exact ⟨ht,diff,nq,hV hA.2 nq⟩

#print axioms u13_actual_shift_sigma_strict
end Q484.Height
