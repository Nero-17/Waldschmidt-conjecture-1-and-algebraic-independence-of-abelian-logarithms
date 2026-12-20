import Q484.HeightFull.HValueJetLong
import Q484.HeightFull.ReceiveShiftPair
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem integral_long_separation (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (F : PowerSeries L) (hF : UnitBound ((p:ℝ)^5) F)
    (x b₂ q : L) (hx : ‖x‖ ≤ 1) (hb : ‖b₂‖ ≤ 1)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0) :
    x ≠ hValue F q / q^2 - b₂/12 := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨hs,hu⟩ := hF.specializes (by exact_mod_cast hp.out.two_le) hq
  have hx' := (IsUltrametricDist.norm_add_le_max x (b₂/12)).trans
    (max_le (hx.trans (one_le_pow₀ hp1.le)) (norm_b₂_div_twelve p _ hb))
  have hf : Specializes q ((p:ℝ)^5) F (q^2*(hValue F q / q^2)) := by
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hn)]
    exact hs
  exact fun h => hValue_x_ne hp1 hn hq hf hu hx' (eq_sub_iff_add_eq.mp h)

variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem torsion_receive_pair (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (q : L) (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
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
    let U := jetShift (initialX (g x) (g y) (g (β P)) (g g₂)) q 0
    let V := jetShift (initialY (g x) (g y) (g (β P)) (g g₂)) q 0
    g x ≠ xq ∧ (g x-xq)^2*(U+g x+xq)=(g y-yq)^2/4 ∧ (g x-xq)*(V+g y)=(g y-yq)*(g x-U) := by
  obtain ⟨hx,hy,hb⟩ := jet_torsion_xyz_long D₀ M e β law p g pos cop card h1 h2 h3 h4 h6 P kill nz
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  exact receive_shift_pair p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ (M.map g) W T h1 h2 h3 h4 h6
    hw hflow x y (β P) q (by rw [ex]; exact hx) (by rw [ey]; exact hy.trans (one_le_pow₀ hp1))
    (hb.trans (le_self_pow₀ hp1 (by decide))) hg₂ hg₃ hq hn z t hs fx fy fb D u aff d1 d2 d3
#print axioms integral_long_separation
#print axioms torsion_receive_pair
end Q484.Height
