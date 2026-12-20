import Q484.HeightFull.HValueCommonLaw
import Q484.HeightFull.SmallJetInitial
import Q484.HeightFull.HValueJetLong
import Q484.HeightFull.RankArchTorusPeriodBounds
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 2200000

theorem chosenTowerLocalBounds {I k K L : Type} [Field k] [DecidableEq k]
    [Field K] [CharZero K] [DecidableEq K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
    (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (coord : D₀.toAffine.Point → Fin 3 → K) (law : JetModelSlopeLaw D₀ M e (fun a => coord a 0))
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (g₂ : K)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (P : I → D₀.toAffine.Point) (kill : ∀ i, N • P i = 0) (nz : ∀ i, P i ≠ 0)
    (ex : ∀ i, coord (P i) 1 = affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.b₂/12)
    (ey : ∀ i, coord (P i) 2 = 2*affineCoords M.toAffine (jetLabelPoint e (P i)) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.a₃)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hg₂ : g g₂ = (M.map g).c₄/12)
    (shift : I → Fin 2 → L) (values : I → Fin 3 → K)
    (hz : ∀ i a, ‖shift i a‖ ≤ ((p:ℝ)^6)⁻¹) :
    let x := fun i => g (coord (P i) 1)
    let y := fun i => g (coord (P i) 2)
    let b := fun i => g (coord (P i) 0)
    let X₀ := fun i => initialX (x i) (y i) (b i) (g g₂)
    let Y₀ := fun i => initialY (x i) (y i) (b i) (g g₂)
    let B₀ := fun i => initialB (x i) (y i) (b i) (g g₂)
    (∀ i (j : Fin 3), ![jetShift (X₀ i) (shift i 0) 0,jetShift (Y₀ i) (shift i 0) 0,
      jetShiftB (B₀ i) (shift i 0) (shift i 1) 0] j = g (values i j)) →
    ∀ i, ‖g (values i 0)‖ ≤ (p:ℝ)^3 ∧ ‖g (values i 1)‖ ≤ ((p:ℝ)^3)^2 ∧
      ‖g (values i 2)‖ ≤ (p:ℝ)^3 := by
  intro x y b X₀ Y₀ B₀ moved i
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  obtain ⟨hb₂,hb₄⟩ := long_b_integral (M.map g) h1 h2 h3 h4
  have hg : ‖g g₂ / 2‖ ≤ (p:ℝ)^6 := by
    refine (norm_g₂_long p (M.map g).b₂ (M.map g).b₄ (g g₂) hb₂ hb₄ ?_).trans
      (pow_le_pow_right₀ hp1 (by decide))
    rw [hg₂,WeierstrassCurve.c₄]
    ring
  obtain ⟨hx,hy,hb⟩ := jet_torsion_xyz_long D₀ M e (fun a => coord a 0) law p g pos cop card
    h1 h2 h3 h4 h6 (P i) (kill i) (nz i)
  obtain ⟨jet,ex₀,ey₀,eb₀⟩ := initial_spec (x i) (y i) (b i) (g g₂)
  have hv : ‖shift i 1‖ ≤ (p:ℝ)^2 := (hz i 1).trans
    ((inv_le_one_of_one_le₀ (one_le_pow₀ hp1)).trans (one_le_pow₀ hp1))
  obtain ⟨hX,hY,hB⟩ := smallJetInitial p jet
    (by rw [ex₀]; unfold x; rw [ex i]; exact hx)
    (by rw [ey₀]; unfold y; rw [ey i]; exact hy.trans (one_le_pow₀ hp1))
    (by rw [eb₀]; exact hb.trans (le_self_pow₀ hp1 (by decide))) hg (hz i 0) hv
  have h23 : (p:ℝ)^2 ≤ (p:ℝ)^3 := pow_le_pow_right₀ hp1 (by decide)
  rw [← moved i 0,← moved i 1,← moved i 2]
  exact ⟨hX.trans h23,hY.trans (h23.trans (le_self_pow₀ (one_le_pow₀ hp1) (by decide))),
    hB.trans h23⟩

#print axioms chosenTowerLocalBounds
end Q484.Signed.Direct

