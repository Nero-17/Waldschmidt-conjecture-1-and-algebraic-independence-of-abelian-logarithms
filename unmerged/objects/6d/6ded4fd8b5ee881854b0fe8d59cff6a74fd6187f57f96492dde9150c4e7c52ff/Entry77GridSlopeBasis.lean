import Q484.Katz.Entry77GridSlopeLift
import Q484.Katz.Entry77GridSlope
namespace Q484.Katz
open Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    {N : ℕ} [NeZero N] (τ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)

variable {K R : Type} [Field K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]

include k in
theorem entry77GridSlopeBasis [CharZero F] [DecidableEq F]
    (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (W : WeierstrassCurve.Affine F) (aff : A.pointsOver F ≃+ W.Point)
    (ha : Nat.card (killedBy N W.Point) = N^2) (inj : Function.Injective data.Λ)
    (σ : F →+* K) (D : WeierstrassCurve R) (U : WeierstrassCurve K)
    (f : killedBy N U.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → K) (law : JetModelSlopeLaw D U f b)
    {V : WeierstrassCurve.Affine ℂ} (vC : ℂ →+ V.Point)
    (chart : ∀ z, data.S z ≠ 0 → ∃ h, vC z = .some (data.X z) (data.Y z/2) h)
    (H : WeierstrassCurve.Affine K) [U.IsElliptic] [H.IsElliptic]
    (h1 : H.a₁ = 0) (h2 : H.a₂ = 0) (h3 : H.a₃ = 0)
    (h4 : H.a₄ = -U.c₄/48) (h6 : H.a₆ = -U.c₆/864)
    (basis : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point)
    (hb : ∀ t, t ≠ 0 → ∃ x y : F,
        (∃ h, vC ((N : ℚ)⁻¹ • data.Λ ((t 0).val,(t 1).val)) =
          .some (τ x) (τ y) h) ∧
        (∃ h, gridModelEquiv U.toAffine H h1 h2 h3 h4 h6 (basis t).val =
          .some (σ x) (σ y) h))
    {I : Type} {J : I → Type} {d : ℕ} {v : Values (F:=F) J}
    {M : FrameForms J d} {C : I → EllipticChart J} {p : Fin d → ℂ}
    (grid : GridManyValues τ.toRingHom v M C p) (i : I) (hz : (C i).ζ = data.ζ)
    (a : ℤ × ℤ) (na : ![(a.1 : ZMod N),(a.2 : ZMod N)] ≠ 0)
    (gridpoint : (M.z i p,M.t i p) = (N : ℚ)⁻¹ • (data.Λ a,data.quasi a)) :
    σ (v.B i) = b (f (basis ![(a.1 : ZMod N),(a.2 : ZMod N)])).val := by
  obtain ⟨β,lift⟩ := entry77GridSlopeLift E e s c g₂ data τ W aff ha inj
  let π := (β.trans basis).trans f
  have xy : ∀ P, P ≠ 0 →
      let x := affineCoords U.toAffine (jetLabelPoint f (π P).val) false
      let y := affineCoords U.toAffine (jetLabelPoint f (π P).val) true
      σ (chosenTowerCoord E e s c k P 1) = x + U.b₂/12 ∧
      σ (chosenTowerCoord E e s c k P 2) = 2*y+U.a₁*x+U.a₃ := by
    intro P hp
    let t := β P
    let u : ℤ × ℤ := ((t 0).val,(t 1).val)
    have htu : ![(u.1 : ZMod N),(u.2 : ZMod N)] = β P := by
      funext j
      fin_cases j <;> simp [u,t]
    have h := lift u
    rw [htu,β.symm_apply_apply] at h
    have spec := chosenTowerCoord_spec E e s c g₂ data τ k deg hc hs P
      ((N : ℚ)⁻¹ • data.Λ u) ((N : ℚ)⁻¹ • data.quasi u) hp h.symm
    obtain ⟨x,y,hx,hy⟩ := hb t ((map_ne_zero_iff _ β.injective).mpr hp)
    obtain ⟨hX,hY⟩ := entry77GridShort τ.toRingHom vC data.S data.X data.Y chart _
      spec.1 x y hx
    have hX' : chosenTowerCoord E e s c k P 1 = x := τ.injective ((spec.2 1).trans hX)
    have hY' : chosenTowerCoord E e s c k P 2 = 2*y := τ.injective ((spec.2 2).trans hY)
    have he : jetLabelPoint f (π P).val = (basis t).val := by
      rw [jetLabelPoint_val f _ (π P).property]
      exact congrArg Subtype.val (f.symm_apply_apply (basis t))
    dsimp only
    rw [he,hX',hY']
    exact entry77GridLong σ U H h1 h2 h3 h4 h6 _ x y hy
  have h := entry77GridSlope E e s c g₂ data τ k deg hc hs σ D U f π card b law xy grid i hz
    (β.symm ![(a.1 : ZMod N),(a.2 : ZMod N)]) ((map_ne_zero_iff _ β.symm.injective).mpr na)
    (by rw [gridpoint]; exact (lift a).symm)
  simpa only [π,AddEquiv.trans_apply,β.apply_symm_apply] using h
#print axioms entry77GridSlopeBasis
end
end Q484.Katz

