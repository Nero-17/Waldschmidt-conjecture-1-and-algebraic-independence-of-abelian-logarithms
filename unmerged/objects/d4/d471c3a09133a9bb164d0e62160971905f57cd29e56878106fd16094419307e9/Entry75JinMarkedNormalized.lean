import Q484.JointCrystal.Entry75JinMarkedAbscissa
import Q484.JointCrystal.Entry75JinMarkedCut
namespace Q484.HeightGrid
open Q484.Height Q484.Tensor
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem entry75JinMarkedNormalized (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (β : D₀.toAffine.Point → K) (law : JetModelSlopeLaw D₀ M e β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f (M.c₄/12) = Λ.g₂) (hf₃ : f (M.c₆/216) = Λ.g₃)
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
    {V : Type} (s : K) (i : V) (pt : V → L) (cut : ℕ)
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (z : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (Y : M.toAffine.Point)
    (move : jetPointMap M g Y = jetPointMap M g (jetLabelPoint e P) +
      longGroupPoint (M.map g) W T (g s * pt i)) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g ((p:K)^3 * (affineCoords M.toAffine Y false + M.b₂/12)))
      (MvPolynomial.eval pt (MvPolynomial.map g (jetCut (jinMarkedLayer p x y (β P) (M.c₄/12) s i) cut))) := by
  exact entry75JinMarkedAbscissa D₀ M e β law p f g (M.c₄/12) (M.c₆/216) Λ d simple zero dz
    hf₂ hf₃ pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow s i pt cut
    (by rw [WeierstrassCurve.map_c₄,map_div₀,map_ofNat])
    (by rw [WeierstrassCurve.map_c₆,map_div₀,map_ofNat]) hq z (f (β P) + ζ z) hs fx fy
    (by rw [add_sub_cancel_right]) D u aff d1 d2 d3 Y move
#print axioms entry75JinMarkedNormalized
end Q484.HeightGrid
