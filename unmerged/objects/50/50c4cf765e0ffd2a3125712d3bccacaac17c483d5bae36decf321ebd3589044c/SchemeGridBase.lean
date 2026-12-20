import Q484.HeightFull.MarkedProjectionData
import Q484.Height.ComplexEmbedding


namespace Q484.Height.MarkedProjectionData
open Q484.Crystal MarkedProjection ComplexFactor Q484.Mixed Q484.FourierCut
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
variable {L F I : Type} [Field L] [Field F] [Algebra L F] [LinearOrder I]
  {J : I → Type} {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
  [GrpObj B] [IsCommMonObj B] {C : Type*} [AddCommGroup C]
  (D : MarkedProjectionData G B F J)
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)



variable [DecidableEq F] [Algebra F ℂ]


theorem gridAffineBase
    (affMap : Tgt →+ WeierstrassCurve.Affine.Point (D.curve.baseChange F))
    (u : ℂ →+ WeierstrassCurve.Affine.Point ((D.curve.baseChange F).baseChange ℂ))
    {N : ℕ} [NeZero N] {q p : Src} (h : N • q = p) (z : I → ℂ)
    (hq : ∀ i, complexPointEmbedding D.curve F (affMap (D.base q i)) = u (z i / N)) :
    ∀ i, u (z i) = complexPointEmbedding D.curve F (affMap (D.base p i)) := by
  intro i
  letI := D.isMon i
  have hb : D.base p i = N • D.base q i := by
    rw [← h]
    exact map_nsmul (mapFieldPoints (D.baseMap i)) _ _
  rw [hb,map_nsmul,map_nsmul,hq,← map_nsmul,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℂ) ≠ 0)]

theorem gridAffineNonzero
    (affMap : Tgt →+ WeierstrassCurve.Affine.Point (D.curve.baseChange F))
    (u : ℂ →+ WeierstrassCurve.Affine.Point ((D.curve.baseChange F).baseChange ℂ))
    (p : Src) (z : I → ℂ) (S : ℂ → ℂ)
    (eqR : ∀ i, u (z i) = complexPointEmbedding D.curve F (affMap (D.base p i)))
    (zeroes : ∀ w, S w = 0 ↔ u w = 0) (inj : Function.Injective affMap)
    (nz : ∀ i, D.base p i ≠ 0) : ∀ i, S (z i) ≠ 0 := by
  intro i
  rw [Ne,zeroes,eqR,map_eq_zero_iff _ (complexPointEmbedding_injective D.curve F),
    map_eq_zero_iff _ inj]
  exact nz i

#print axioms gridAffineBase
#print axioms gridAffineNonzero
end Q484.Height.MarkedProjectionData
