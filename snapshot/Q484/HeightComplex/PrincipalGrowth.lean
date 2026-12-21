import Q484.HeightComplex.PrincipalCompact

noncomputable section
namespace Q484.Height.FW
open ComplexFactor MarkedProjection Q484.CompareFull Q484.HeightComplex
set_option maxHeartbeats 2000000

theorem modeHyp {I : Type} {K : I → Type} [∀ i, Fintype (K i)]
    (E : EllipticChart K) (i : I) (P : Periods) (S : Finset ℂ)
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (e : AnalyticIndex K ≃ Fin d)
    (hM : IsUnit M.det) (Λ η : ℤ × ℤ →+ ℂ) (hs : SigmaPeriods E.S Λ η)
    (hc : ∀ (r : Fin 2) (j : Fin d),
      M j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η (if r = 0 then (1,0) else (0,1)) else 0))
    (hp : ∀ k, Λ k = period P k) (hzero : ∀ z, E.S z = 0 → ∃ k, z = period P k)
    (h₀ : 0 ∈ S) (hm : ∀ j, -E.q i j ∈ S)
    (D : Set ℂ) (hD : IsCompact D) (hrep : ∀ z, ∃ k, z + Λ k ∈ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (w : BoundedFrequency d m) (r : ℝ),
      (0 < r ∧ r ≤ 1) →
      (∀ u ∈ S, ∀ v ∈ S, ∀ k : ℤ × ℤ, u ≠ v ∨ k ≠ 0 → 2*r < ‖u-v-period P k‖) →
      Hyp P S (factor E i (modeA M w e i) (modeB M w e i) (modeH w e i)) r
        (Real.exp ((2*C*C + Fintype.card (K i)*C)*m/r)) := by
  obtain ⟨a,ha,ha'⟩ := compactBounds E i hs hzero h₀ hm D hD
  let C := max a (modeCost M + ∑ j, ‖E.q i j‖)
  have hC : 0 ≤ C := ha.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro m w r hr hsep
  have shift (k : ℤ × ℤ) (z : ℂ) (hz : ∀ u ∈ S, ∀ j, z - u ≠ period P j) :
      factor E i (modeA M w e i) (modeB M w e i) (modeH w e i) (z + Λ k) =
      factor E i (modeA M w e i) (modeB M w e i) (modeH w e i) z := by
    obtain ⟨h,h'⟩ := off_sigma E i hzero h₀ hm z hz
    exact mode_periodic E i M w e hM Λ η hs hc k z h h'
  refine ⟨h₀,hr,hsep,fun k z hz => by rw [← hp]; exact shift k z hz,?_,?_⟩
  · intro z hz
    obtain ⟨h,h'⟩ := off_sigma E i hzero h₀ hm z hz
    exact factor_regular E i _ _ _ z h h'
  · intro z hz
    obtain ⟨k,hk⟩ := hrep z
    rw [← shift k z (off_away hr.1 hz)]
    have ht : away P S r (z + Λ k) := by
      intro u hu l
      have h := hz u hu (l-k)
      rw [← hp, map_sub] at h
      rwa [← hp, show z + Λ k - u - Λ l = z - u - (Λ l - Λ k) by ring]
    obtain ⟨hz',hζ,hu⟩ := ha' _ hk r hr.1 hr.2 ht
    obtain ⟨hS,hS'⟩ := off_sigma E i hzero h₀ hm _ (off_away hr.1 ht)
    obtain ⟨hA,hB,hh⟩ := frequencyBounds E i M e w
    have hcost : (modeCost M + ∑ j, ‖E.q i j‖) * (m : ℝ) ≤ C*m :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    have hratio : a/r ≤ C/r := div_le_div_of_nonneg_right (le_max_left _ _) hr.1.le
    have hg := chart_log_growth Finset.univ (modeH w e i) (E.sigmaRatio i (z + Λ k))
      (modeA M w e i) (adjustedB (modeB M w e i) (modeH w e i) (E.q i))
      (z + Λ k) (E.ζ (z + Λ k)) C m r hC (Nat.cast_nonneg _) hr.1
      (hA.trans hcost) (hB.trans hcost) (hz'.trans hratio) (hζ.trans hratio)
      (fun j _ => hh j) (fun j _ => ratio_ne E i hS j (hS' j))
      (fun j _ => (hu j).1.trans hratio) (fun j _ => (hu j).2.trans hratio)
    rw [Finset.card_univ] at hg
    have hne : factor E i (modeA M w e i) (modeB M w e i) (modeH w e i) (z + Λ k) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr
        fun j _ => zpow_ne_zero _ (ratio_ne E i hS j (hS' j)))
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hne)).mp hg

end Q484.Height.FW
