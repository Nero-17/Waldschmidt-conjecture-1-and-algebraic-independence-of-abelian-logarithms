import Q484.HeightFull.RankArchVectorLongBeta
import Q484.HeightFull.RankArchDiskLabel

namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem rankArchVectorLift {B V I C : Type} [AddCommGroup B] [AddCommGroup V]
    [AddCommGroup C] {N : ℕ} (U : AddSubgroup V) (hT : killedBy N V ≤ U)
    (π : I → V →+ B) (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N V ≃+ (I → ZMod N × ZMod N) × C)
    (ht : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val) (i : I) :
    Function.Surjective (torsionProjection N ((π i).comp U.subtype)) := by
  intro c
  let a : (I → ZMod N × ZMod N) × C := (fun _ => coords c, 0)
  let t : U := ⟨(basis.symm a).val,hT (basis.symm a).property⟩
  have hn : N • t = 0 := Subtype.ext (show N • (basis.symm a).val = 0 from (basis.symm a).property)
  refine ⟨⟨t,hn⟩,Subtype.ext ?_⟩
  change π i (basis.symm a).val = c.val
  rw [ht]
  exact congrArg Subtype.val (coords.symm_apply_apply c)

theorem rankArchVectorAllBeta (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (β : D₀.toAffine.Point → K) (law : JetModelSlopeLaw D₀ M e β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N)
    (coords : killedBy N D₀.toAffine.Point ≃+ ZMod N × ZMod N)
    (arch : ∀ P : D₀.toAffine.Point, N • P = 0 → P ≠ 0 → ∃ z : ℂ, S z ≠ 0 ∧
      f (affineCoords M.toAffine (jetLabelPoint e P) false + M.b₂/12) = Λ.weierstrassP z ∧
      f (2*affineCoords M.toAffine (jetLabelPoint e P) true +
        M.a₁*affineCoords M.toAffine (jetLabelPoint e P) false + M.a₃) = Λ.derivWeierstrassP z)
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
    {U : Type} [AddCommGroup U] (h : U →+ G) (π₀ : U →+ D₀.toAffine.Point)
    (lift : Function.Surjective (torsionProjection N π₀))
    (j : D₀.toAffine.Point →+ (M.map g).toAffine.Point) (inj : Function.Injective j)
    (size : Nat.card {a : (M.map g).toAffine.Point // N • a = 0} = N^2)
    (proj : ∀ x, π (h x) = j (π₀ x))
    (label : ∀ P : D₀.toAffine.Point, N • P = 0 → P ≠ 0 →
      j P = jetPointMap M g (jetLabelPoint e P))
    (value : ∀ t, N • t = 0 → π₀ t ≠ 0 → b (h t) = g (β (π₀ t)))
    (Z : G) (div : ∀ x, ∃ m : ℤ, N • h x = m • Z)
    (r : parameterDisk p L) (hr : π Z = (param r).val)
    (small : ‖b Z + longL (M.map g) W T r.val‖ ≤ ((p:ℝ)^6)⁻¹)
    (good : U → Prop) (out : ∀ x, good x → π₀ x ∉ H.comap j) :
    ∀ x, good x → ‖b (h x)‖ ≤ (p:ℝ)^2 := by
  letI : NeZero N := ⟨pos.ne'⟩
  have card : Nat.card (killedBy N D₀.toAffine.Point) = N^2 := by
    rw [Nat.card_congr coords.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  intro x hx
  obtain ⟨m,hm⟩ := div x
  have mem : x ∈ rankArchDiskSubgroup π₀ (H.comap j) N := by
    change j (N • π₀ x) ∈ H
    rw [map_nsmul,← proj,← map_nsmul,hm,map_zsmul,hr]
    exact H.zsmul_mem (param r).property m
  obtain ⟨c,q,nz,eq,_⟩ := rankArchDiskLabel j inj param cop coords size mem (out x hx)
  obtain ⟨t,ht⟩ := lift c
  have pt : π₀ t.val = c.val := congrArg Subtype.val ht
  have nt : N • t.val = 0 := t.property
  have nr : N • h t.val = 0 := by rw [← map_nsmul,nt,map_zero]
  have lab : π (h t.val) = jetPointMap M g (jetLabelPoint e c.val) := by
    rw [proj,pt,label c.val c.property nz]
  have val : b (h t.val) = g (β c.val) := by
    rw [value t.val nt (pt.trans_ne nz),pt]
  have hq : π (h x - h t.val) = (param q).val := by
    rw [map_sub,proj,proj,pt,eq,add_sub_cancel_left]
  obtain ⟨z,hs,fx,fy⟩ := arch c.val c.property nz
  exact rankArchVectorLongBeta D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card c.val c.property nz _ _ rfl rfl W T h1 h2 h3 h4 h6 hw hflow hg₂ hg₃
    z (f (β c.val) + ζ z) hs fx fy (add_sub_cancel_right _ _).symm D u aff d1 d2 d3
    H param he π b add axis (h t.val) (h x) Z m nr hm lab val q r hq hr small

#print axioms rankArchVectorLift
#print axioms rankArchVectorAllBeta
end Q484.Height
