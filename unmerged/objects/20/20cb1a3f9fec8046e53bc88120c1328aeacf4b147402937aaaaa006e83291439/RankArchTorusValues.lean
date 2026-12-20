import Q484.HeightFull.LongShiftDisk
import Q484.HeightDisk.TranslateJet
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem rankArchTorusPair
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (u v c u' v' c' : L) (F : PowerSeries L) (g₂ z t r : L)
    {x y b : ℕ → L} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖g₂/2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (xa : x 0 = u) (ya : y 0 = v) (ba : b 0 = c)
    (xr : jetShift x z 0 = u') (yr : jetShift y z 0 = v')
    (br : jetShiftB b z t 0 = c') :
    hValue (initialH F u v c g₂) r = hValue (scalarSeries F * hExpSeries (hJetKernel x (b 0))) r ∧
    hValue (initialH F u' v' c' g₂) r = hValue (scalarSeries F * hExpSeries
      (hJetKernel (jetShift x z) (jetShiftB b z t 0))) r := by
  have identify {u v c : L} {X Y C : ℕ → L} (j : HJet X Y C g₂)
      (ex : X 0 = u) (ey : Y 0 = v) (eb : C 0 = c) :
      hValue (initialH F u v c g₂) r =
        hValue (scalarSeries F * hExpSeries (hJetKernel X (C 0))) r := by
    obtain ⟨hj,h₁,h₂,h₃⟩ := initial_spec u v c g₂
    have eq : initialX u v c g₂ = X :=
      funext fun n => (hj.uniq j (h₁.trans ex.symm) (h₂.trans ey.symm) (h₃.trans eb.symm) n).1
    rw [initialH,eq,eb]
  exact ⟨identify jet xa ya ba, identify
    (translateJet p (v := t) jet hx hy hb hg hz ht).1 xr yr br⟩

theorem rankArchTorusValuesOfShift {G : Type} [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (U V B : G → L) (R a : G) (F : PowerSeries L) (g₂ z t r : L)
    {x y b : ℕ → L} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖g₂/2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (xa : x 0 = U a) (ya : y 0 = V a) (ba : b 0 = B a)
    (xr : jetShift x z 0 = U (R+a)) (yr : jetShift y z 0 = V (R+a))
    (br : jetShiftB b z t 0 = B (R+a)) :
    let W := fun i => hValue (initialH F (U i) (V i) (B i) g₂) r
    W a = hValue (scalarSeries F * hExpSeries (hJetKernel x (b 0))) r ∧
    W (R+a) = hValue (scalarSeries F * hExpSeries
      (hJetKernel (jetShift x z) (jetShiftB b z t 0))) r := by
  exact rankArchTorusPair p _ _ _ _ _ _ F g₂ z t r jet hx hy hb hg hz ht xa ya ba xr yr br


theorem rankArchTorusValues (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (hx : ‖g x‖ ≤ (p:ℝ)^3) (hy : ‖g y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖g (β P)‖ ≤ (p:ℝ)^3) (hg : ‖g g₂/2‖ ≤ ((p:ℝ)^3)^3)
    (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) (F : PowerSeries L) (r : L) :
    let Y := jetPointMap M g (jetLabelPoint e P) + longGroupPoint (M.map g) W T q
    let X₀ := initialX (g x) (g y) (g (β P)) (g g₂)
    let B₀ := initialB (g x) (g y) (g (β P)) (g g₂)
    hValue (initialH F (g x) (g y) (g (β P)) (g g₂)) r =
      hValue (scalarSeries F * hExpSeries (hJetKernel X₀ (B₀ 0))) r ∧
    hValue (initialH F (affineCoords (M.map g).toAffine Y false + (M.map g).b₂/12)
      (2*affineCoords (M.map g).toAffine Y true +
        (M.map g).a₁*affineCoords (M.map g).toAffine Y false + (M.map g).a₃)
      (g (β P) + v - longL (M.map g) W T q -
        longDiskSlope (M.map g) (jetPointMap M g (jetLabelPoint e P)) (longGroupPoint (M.map g) W T q))
      (g g₂)) r = hValue (scalarSeries F * hExpSeries
        (hJetKernel (jetShift X₀ q) (jetShiftB B₀ q v 0))) r := by
  obtain ⟨_,xr,yr,br⟩ := longShiftDisk D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow q v hg₂ hg₃ hq
    z t hs fx fy fb D u aff d1 d2 d3
  obtain ⟨j,ax,ay,ab⟩ := initial_spec (g x) (g y) (g (β P)) (g g₂)
  exact rankArchTorusPair p _ _ _ _ _ _ F (g g₂) q v r j
    (by rwa [ax]) (by rwa [ay]) (by rwa [ab]) hg hq hv ax ay ab xr yr br
#print axioms rankArchTorusValuesOfShift
#print axioms rankArchTorusValues
end Q484.Height

