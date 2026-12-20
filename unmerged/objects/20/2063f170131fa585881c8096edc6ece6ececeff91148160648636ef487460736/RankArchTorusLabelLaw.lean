import Q484.HeightFull.RankArchTorusJetPair
import Q484.HeightFull.HValueJetSplit
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.HeightFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [DecidableEq K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
theorem rankArchTorusLabelLaw {A G : Type} [AddCommGroup A] [AddCommGroup G]
    {f : K →+* ℂ} {g₂ : K} {x y : A → K} {S : ℂ → ℂ} {lg : A → ℂ}
    (d : MarkedArchSigmaData f g₂ x y S lg)
    (π : G →+ A) (β : G → K) (a : G) (ha : π a ≠ 0)
    (M : WeierstrassCurve K) {N : ℕ}
    (b : M.toAffine.Point → K)
    (law : JetModelSlopeLaw M M (AddEquiv.refl (killedBy N M.toAffine.Point)) b)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (g₃ : K) (Λ : PeriodPair)
    (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card (killedBy N M.toAffine.Point) = N^2)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (P : A →+ (M.map g).toAffine.Point) (inj : Function.Injective P)
    (U : killedBy N M.toAffine.Point)
    (label : P (π a) = jetPointMap M g U.val) (hb : β a = b U.val)
    (hx : ∀ v, v ≠ 0 → g (x v) = affineCoords (M.map g).toAffine (P v) false + (M.map g).b₂/12)
    (hy : ∀ v, v ≠ 0 → g (y v) = 2*affineCoords (M.map g).toAffine (P v) true +
      (M.map g).a₁*affineCoords (M.map g).toAffine (P v) false + (M.map g).a₃) :
    ∀ r v : L, ‖r‖ ≤ ((p:ℝ)^6)⁻¹ →
      let Y := P (π a) + longGroupPoint (M.map g) W T r
      jetShift (initialX (g (x (π a))) (g (y (π a))) (g (β a)) (g g₂)) r 0 =
        affineCoords (M.map g).toAffine Y false + (M.map g).b₂/12 ∧
      jetShift (initialY (g (x (π a))) (g (y (π a))) (g (β a)) (g g₂)) r 0 =
        2*affineCoords (M.map g).toAffine Y true +
        (M.map g).a₁*affineCoords (M.map g).toAffine Y false + (M.map g).a₃ ∧
      jetShiftB (initialB (g (x (π a))) (g (y (π a))) (g (β a)) (g g₂)) r v 0 =
        g (β a) + v - longL (M.map g) W T r -
          longDiskSlope (M.map g) (P (π a)) (longGroupPoint (M.map g) W T r) := by
  have nz : U.val ≠ 0 := by
    intro h
    exact ((map_ne_zero_iff P inj).mpr ha) (by rw [label,h,map_zero])
  have ax : x (π a) = affineCoords M.toAffine U.val false + M.b₂/12 := by
    apply g.injective
    rw [hx _ ha,label,jetPointMap_coords,map_add,map_div₀,map_ofNat,WeierstrassCurve.map_b₂]
  have ay : y (π a) = 2*affineCoords M.toAffine U.val true +
      M.a₁*affineCoords M.toAffine U.val false + M.a₃ := by
    apply g.injective
    simp only [hy _ ha,label,jetPointMap_coords,map_add,map_mul,map_ofNat]
    <;> rfl
  have disc := d.disc
  rw [ex,ey] at disc
  have h := rankArchTorusJetLaw M M _ b law p f g g₂ g₃ Λ disc d.periods.simple zero dz hf₂ hf₃
    pos cop card U.val U.property nz (x (π a)) (y (π a))
    (by rw [jetLabelPoint_refl U.val U.property]; exact ax)
    (by rw [jetLabelPoint_refl U.val U.property]; exact ay)
    W T h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ (lg (π a)) (f (b U.val) + d.ζ (lg (π a)))
    (d.nz _ _ (d.law _) ha) ((d.hp _ _ (d.law _) ha).trans (congrFun ex _))
    ((d.hy _ _ (d.law _) ha).trans (congrFun ey _)) (by rw [add_sub_cancel_right])
    D u aff d1 d2 d3
  rw [jetLabelPoint_refl U.val U.property] at h
  rw [label,hb]
  exact h
#print axioms rankArchTorusLabelLaw
end Q484.Height
