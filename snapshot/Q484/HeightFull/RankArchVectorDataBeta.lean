import Q484.HeightFull.RankArchVectorAllBeta
import Q484.HeightFull.RankArchTorusLabelLaw

namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.HeightFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [DecidableEq K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true

theorem rankArchVectorDataBeta {A : Type} [AddCommGroup A]
    {f : K →+* ℂ} {g₂ : K} {x y : A → K} {S : ℂ → ℂ} {lg : A → ℂ}
    (d : MarkedArchSigmaData f g₂ x y S lg)
    (M : WeierstrassCurve K) {N : ℕ}
    (β : M.toAffine.Point → K)
    (law : JetModelSlopeLaw M M (AddEquiv.refl (killedBy N M.toAffine.Point)) β)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (g₃ : K) (Λ : PeriodPair)
    (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N)
    (coords : killedBy N M.toAffine.Point ≃+ ZMod N × ZMod N)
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
    {G : Type} [AddCommGroup G]
    (H : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val)
    (π : G →+ (M.map g).toAffine.Point) (b : G → L)
    (add : ∀ a c, π a ≠ 0 → π c ≠ 0 → π a + π c ≠ 0 →
      b (a+c) = b a + b c - (longAffineSlope (M.map g) (π a) (π c) + (M.map g).a₁/2))
    (axis : ∀ a c, π a = 0 ∨ π c = 0 ∨ π a + π c = 0 → b (a+c) = b a + b c)
    {U : Type} [AddCommGroup U] (h : U →+ G) (π₀ : U →+ M.toAffine.Point)
    (lift : Function.Surjective (torsionProjection N π₀))
    (size : Nat.card {a : (M.map g).toAffine.Point // N • a = 0} = N^2)
    (P : A →+ (M.map g).toAffine.Point) (ρ : U →+ A)
    (eq : ∀ a, P (ρ a) = jetPointMap M g (π₀ a))
    (proj : ∀ a, π (h a) = P (ρ a))
    (hx : ∀ v, v ≠ 0 → g (x v) = affineCoords (M.map g).toAffine (P v) false + (M.map g).b₂/12)
    (hy : ∀ v, v ≠ 0 → g (y v) = 2*affineCoords (M.map g).toAffine (P v) true +
      (M.map g).a₁*affineCoords (M.map g).toAffine (P v) false + (M.map g).a₃)
    (value : ∀ t, N • t = 0 → π₀ t ≠ 0 → b (h t) = g (β (π₀ t)))
    (Z : G) (div : ∀ x, ∃ m : ℤ, N • h x = m • Z)
    (r : parameterDisk p L) (hr : π Z = (param r).val)
    (small : ‖b Z + longL (M.map g) W T r.val‖ ≤ ((p:ℝ)^6)⁻¹)
    (good : U → Prop) (out : ∀ x, good x → ρ x ∉ H.comap P) :
    ∀ x, good x → ‖b (h x)‖ ≤ (p:ℝ)^2 := by

  have disc := d.disc
  rw [ex,ey] at disc
  refine rankArchVectorAllBeta M M _ β law p f g g₂ g₃ Λ disc d.periods.simple zero dz
    hf₂ hf₃ pos cop coords ?_ W T h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ D u aff d1 d2 d3
    H param he π b add axis h π₀ lift (jetPointMap M g) (jetPointMap_inj M g) size
    (fun a => (proj a).trans (eq a)) ?_ value Z div r hr small good ?_
  · intro c hc nz
    obtain ⟨t,ht⟩ := lift ⟨c,hc⟩
    have pt : π₀ t.val = c := congrArg Subtype.val ht
    have lab : P (ρ t.val) = jetPointMap M g c := by rw [eq,pt]
    have ha : ρ t.val ≠ 0 := by
      intro hh
      exact ((map_ne_zero_iff (jetPointMap M g) (jetPointMap_inj M g)).mpr nz)
        (by rw [← lab,hh,map_zero])
    have ax : x (ρ t.val) = affineCoords M.toAffine c false + M.b₂/12 := by
      apply g.injective
      rw [hx _ ha,lab,jetPointMap_coords,map_add,map_div₀,map_ofNat,WeierstrassCurve.map_b₂]
    have ay : y (ρ t.val) = 2*affineCoords M.toAffine c true +
        M.a₁*affineCoords M.toAffine c false + M.a₃ := by
      apply g.injective
      simp only [hy _ ha,lab,jetPointMap_coords,map_add,map_mul,map_ofNat]
      <;> rfl
    rw [jetLabelPoint_refl c hc,← ax,← ay]
    exact ⟨lg (ρ t.val),d.nz _ _ (d.law _) ha,
      (d.hp _ _ (d.law _) ha).trans (congrFun ex _),
      (d.hy _ _ (d.law _) ha).trans (congrFun ey _)⟩
  · intro c hc _
    rw [jetLabelPoint_refl c hc]
  · intro a hgood
    change jetPointMap M g (π₀ a) ∉ H
    rw [← eq]
    exact out a hgood
#print axioms rankArchVectorDataBeta
end Q484.Height
