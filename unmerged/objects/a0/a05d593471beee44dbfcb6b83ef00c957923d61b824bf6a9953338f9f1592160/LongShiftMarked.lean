import Q484.HeightFull.LongShiftLabel
import Q484.HeightFull.ShiftBInitial
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem longShiftMarked (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (q v : L) (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f (β P) = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0) :
    let F := longX W⁻¹ T (M.map g).b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3
    let Y := jetPointMap M g (jetLabelPoint e P) + longGroupPoint (M.map g) W T q
    Y ≠ 0 ∧
    jetShift (initialX (g x) (g y) (g (β P)) (g g₂)) q 0 =
      affineCoords (M.map g).toAffine Y false + (M.map g).b₂/12 ∧
    jetShift (initialY (g x) (g y) (g (β P)) (g g₂)) q 0 =
      2*affineCoords (M.map g).toAffine Y true +
      (M.map g).a₁*affineCoords (M.map g).toAffine Y false + (M.map g).a₃ ∧
    jetShiftB (initialB (g x) (g y) (g (β P)) (g g₂)) q v 0 =
      g (β P) + v - (if q = 0 then 0 else q⁻¹ + hValue (derivative (sigmaLog F)) q) -
        (if q = 0 then 0 else (g y-yq)/(2*(g x-xq))) := by
  intro F xq yq Y
  obtain ⟨nY,hx',hy'⟩ := longShiftLabel D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow q hg₂ hg₃ hq
    z t hs fx fy fb D u aff d1 d2 d3
  refine ⟨nY,hx',hy',?_⟩
  by_cases hn : q = 0
  · rw [if_pos hn,if_pos hn,sub_zero,sub_zero,hn]
    obtain ⟨_,_,_,hb⟩ := initial_spec (g x) (g y) (g (β P)) (g g₂)
    rw [jetShiftB,if_pos rfl,jetShift_at_zero,hb]
  rw [if_neg hn,if_neg hn,← sub_sub]
  obtain ⟨hx,hy,hb⟩ := jet_torsion_xyz_long D₀ M e β law p g pos cop card h1 h2 h3 h4 h6 P kill nz
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  exact shift_b_initial p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ (M.map g) W T h1 h2 h3 h4 h6
    hw hflow x y (β P) q (by rw [ex]; exact hx) (by rw [ey]; exact hy.trans (one_le_pow₀ hp1))
    (hb.trans (le_self_pow₀ hp1 (by decide))) hg₂ hg₃ hq hn z t hs fx fy fb v
#print axioms longShiftMarked
end Q484.Height
