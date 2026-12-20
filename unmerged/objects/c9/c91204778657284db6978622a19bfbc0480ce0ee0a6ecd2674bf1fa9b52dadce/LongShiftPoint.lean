import Q484.HeightFull.ReceiveShiftPair
import Q484.HeightFull.LongShiftIdentify
import Q484.HeightFull.HValueJetBounds
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal WeierstrassCurve.Affine
variable {K L : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2400000
theorem longShiftPoint [DecidableEq L] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : K) (q : L)
    (hx : ‖g x‖ ≤ (p:ℝ)^2) (hy : ‖g y‖ ≤ (p:ℝ)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f b = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0) 
    (P Q : E.toAffine.Point) (np : P ≠ 0) (nq : Q ≠ 0)
    (ex : g x = affineCoords E.toAffine P false + E.b₂/12)
    (ey : g y = 2*affineCoords E.toAffine P true + E.a₁*affineCoords E.toAffine P false + E.a₃)
    (eu : longPointX E W T q = affineCoords E.toAffine Q false)
    (ev : longPointY E W T q = affineCoords E.toAffine Q true) :
    P+Q ≠ 0 ∧
    jetShift (initialX (g x) (g y) (g b) (g g₂)) q 0 =
      affineCoords E.toAffine (P+Q) false + E.b₂/12 ∧
    jetShift (initialY (g x) (g y) (g b) (g g₂)) q 0 =
      2*affineCoords E.toAffine (P+Q) true + E.a₁*affineCoords E.toAffine (P+Q) false + E.a₃ := by
  have pair := receive_shift_pair p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ E W T h1 h2 h3 h4 h6
    hw hflow x y b q hx hy hb hg₂ hg₃ hq hn z t hs fx fy fb D u aff d1 d2 d3
  obtain ⟨hne,he⟩ := longShiftIdentify E W T q _ _ _ _ (g x) (g y)
    (jetShift (initialX (g x) (g y) (g b) (g g₂)) q 0)
    (jetShift (initialY (g x) (g y) (g b) (g g₂)) q 0) ex ey eu ev pair
  cases P with
  | zero => exact (np rfl).elim
  | some a c ha =>
    cases Q with
    | zero => exact (nq rfl).elim
    | some r s hr =>
      have ne : ¬ (a = r ∧ c = E.toAffine.negY r s) := fun h => hne h.1
      rw [Point.add_some ne]
      refine ⟨?_,he⟩
      intro e
      cases e
#print axioms longShiftPoint
end Q484.Height

