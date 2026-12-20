import Q484.HeightFull.LongShiftPoint
import Q484.HeightFull.LongDivisionLabel
import Q484.HeightFull.JetShiftCompose
import Q484.HeightFull.HValueJetLong
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem longShiftLabel (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (β : D₀.toAffine.Point → K) (law : JetModelSlopeLaw D₀ M e β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (P : D₀.toAffine.Point) (kill : N • P = 0) (nz : P ≠ 0)
    (x y : K)
    (ex : x = affineCoords M.toAffine (jetLabelPoint e P) false + M.b₂/12)
    (ey : y = 2*affineCoords M.toAffine (jetLabelPoint e P) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e P) false + M.a₃)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (q : L) (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f (β P) = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0) :
    let Y := jetPointMap M g (jetLabelPoint e P) + longGroupPoint (M.map g) W T q
    Y ≠ 0 ∧
    jetShift (initialX (g x) (g y) (g (β P)) (g g₂)) q 0 =
      affineCoords (M.map g).toAffine Y false + (M.map g).b₂/12 ∧
    jetShift (initialY (g x) (g y) (g (β P)) (g g₂)) q 0 =
      2*affineCoords (M.map g).toAffine Y true +
      (M.map g).a₁*affineCoords (M.map g).toAffine Y false + (M.map g).a₃ := by
  have np : jetPointMap M g (jetLabelPoint e P) ≠ 0 := by
    intro h
    have he := jetPointMap_inj M g (h.trans (map_zero (jetPointMap M g)).symm)
    rw [jetLabelPoint_val e P kill] at he
    have eq : e.symm ⟨P,kill⟩ = 0 := Subtype.ext he
    exact nz (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have ax : g x = affineCoords (M.map g).toAffine (jetPointMap M g (jetLabelPoint e P)) false +
      (M.map g).b₂/12 := by
    rw [ex,jetPointMap_coords,map_add,map_div₀,map_ofNat]
    simp only [WeierstrassCurve.b₂,map_add,map_pow,map_mul,map_ofNat]
    <;> rfl
  have ay : g y = 2*affineCoords (M.map g).toAffine (jetPointMap M g (jetLabelPoint e P)) true +
      (M.map g).a₁*affineCoords (M.map g).toAffine (jetPointMap M g (jetLabelPoint e P)) false +
        (M.map g).a₃ := by
    simp only [ey,jetPointMap_coords,map_add,map_mul,map_ofNat]
    <;> rfl
  by_cases hn : q = 0
  · subst q
    obtain ⟨_,ix,iy,_⟩ := initial_spec (g x) (g y) (g (β P)) (g g₂)
    obtain ⟨jx,jy,_⟩ := jetShift_zero_xyz (initialX (g x) (g y) (g (β P)) (g g₂))
      (initialY (g x) (g y) (g (β P)) (g g₂)) (initialB (g x) (g y) (g (β P)) (g g₂)) 0
    dsimp only
    rw [longGroupPoint_zero,add_zero,jx,jy,ix,iy]
    exact ⟨np,ax,ay⟩
  obtain ⟨hx,hy,hb⟩ := jet_torsion_xyz_long D₀ M e β law p g pos cop card h1 h2 h3 h4 h6 P kill nz
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have he : (M.map g).toAffine.Equation (longPointX (M.map g) W T q) (longPointY (M.map g) W T q) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    linear_combination (longPoint p (M.map g) W T h1 h2 h3 h4 h6 hw hflow q hq hn).1
  have eq := longGroupPoint_some (M.map g) W T q hn he
  refine longShiftPoint p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ (M.map g) W T h1 h2 h3 h4 h6
    hw hflow x y (β P) q (by rw [ex]; exact hx) (by rw [ey]; exact hy.trans (one_le_pow₀ hp1))
    (hb.trans (le_self_pow₀ hp1 (by decide))) hg₂ hg₃ hq hn z t hs fx fy fb D u aff d1 d2 d3
    _ (longGroupPoint (M.map g) W T q) np ?_ ax ay ?_ ?_
  · rw [eq]
    intro h
    cases h
  · rw [eq]; rfl
  · rw [eq]; rfl
#print axioms longShiftLabel
end Q484.Height
