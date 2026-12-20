import Q484.HeightFull.LongShiftDisk
import Q484.HeightFull.RankArchTorusDiskMu
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem rankArchTorusJetLaw (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)

    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f (β P) = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0) :
    ∀ q v : L, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ →
    let Y := jetPointMap M g (jetLabelPoint e P) + longGroupPoint (M.map g) W T q

    jetShift (initialX (g x) (g y) (g (β P)) (g g₂)) q 0 =
      affineCoords (M.map g).toAffine Y false + (M.map g).b₂/12 ∧
    jetShift (initialY (g x) (g y) (g (β P)) (g g₂)) q 0 =
      2*affineCoords (M.map g).toAffine Y true +
      (M.map g).a₁*affineCoords (M.map g).toAffine Y false + (M.map g).a₃ ∧
    jetShiftB (initialB (g x) (g y) (g (β P)) (g g₂)) q v 0 =
      g (β P) + v - longL (M.map g) W T q -
        longDiskSlope (M.map g) (jetPointMap M g (jetLabelPoint e P)) (longGroupPoint (M.map g) W T q) := by
  intro q v hq
  exact (longShiftDisk D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow q v hg₂ hg₃ hq
    z t hs fx fy fb D u aff d1 d2 d3).2
#print axioms rankArchTorusJetLaw
theorem rankArchTorusJetPair {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (p : ℕ) (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (σ : K →+* L) (g₂ : K) (x y : A → K) (π : G →+ A) (β : G → K)
    (R a : G) (P : A →+ E.toAffine.Point) (V : E.toAffine.Point)
    (z t q : L) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (ha : P (π a) = V) (hr : P (π R) = longGroupPoint E W Z z)
    (hne : π (R+a) ≠ 0)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (hb : σ (β (R+a)) = σ (β a) + t - longL E W Z z -
      longDiskSlope E (P (π a)) (longGroupPoint E W Z z))
    (law : ∀ r v : L, ‖r‖ ≤ ((p:ℝ)^6)⁻¹ →
      let Y := V + longGroupPoint E W Z r
      jetShift (initialX (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)) r 0 =
        affineCoords E.toAffine Y false + E.b₂/12 ∧
      jetShift (initialY (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)) r 0 =
        2*affineCoords E.toAffine Y true + E.a₁*affineCoords E.toAffine Y false + E.a₃ ∧
      jetShiftB (initialB (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)) r v 0 =
        σ (β a) + v - longL E W Z r - longDiskSlope E V (longGroupPoint E W Z r)) :
    let X₀ := initialX (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)
    let Y₀ := initialY (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)
    let B₀ := initialB (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)
    jetShift X₀ z 0 = σ (x (π (R+a))) ∧
    jetShift Y₀ z 0 = σ (y (π (R+a))) ∧
    jetShiftB B₀ z t 0 = σ (β (R+a)) ∧
    jetShiftB B₀ (z+q) 0 0 = B₀ 0 + 0 - longL E W Z (z+q) -
      longDiskSlope E (P (π a)) (longGroupPoint E W Z (z+q)) := by
  intro X₀ Y₀ B₀
  have he : P (π (R+a)) = V + longGroupPoint E W Z z := by
    rw [map_add π,map_add P,hr,ha,add_comm]
  have hs := (IsUltrametricDist.norm_add_le_max z q).trans (max_le hz hq)
  have ba : B₀ 0 = σ (β a) :=
    (initial_spec (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)).2.2.2
  rw [hx _ hne,hy _ hne,he,hb,ha,ba]
  exact ⟨(law z t hz).1,(law z t hz).2.1,(law z t hz).2.2,(law (z+q) 0 hs).2.2⟩
#print axioms rankArchTorusJetPair
end Q484.Height

