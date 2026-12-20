import Q484.HeightFull.GridRootTorsionLift
import Q484.HeightComplex.PoleRootBasis
import Q484.HeightFull.GridCenterValues
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
    {G₀ B₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (datum : MarkedProjectionData G₀ B₀ L (upperMarks (I := I)))
local notation "U" => schemePoints G₀ (Over.mk (fieldSpecMap K L))
local notation "H" => schemePoints B₀ (Over.mk (fieldSpecMap K L))
local notation "W" => datum.curve
local notation "basePt" => datum.base
local notation "mark" => datum.marks
local notation "Pt" => Point (datum.curve.baseChange L)
local notation "Idx" => (I ⊕ (Bool × Fin 2))
theorem hpRootBaseDatum (φ : H →+ Pt) (uni : ℂ →+ Point ((datum.curve.baseChange L).baseChange ℂ))
    (Λ : ℤ × ℤ →+ ℂ) (surj : Function.Surjective uni)
    (exactness : ∀ x, uni x = 0 ↔ ∃ v, Λ v = x)
    (β : killedBy N H ≃+ ZMod N × ZMod N)
    (hβ : ∀ v : ℤ × ℤ, complexPointEmbedding W L
      (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = uni (Λ v / N))
    (basis : killedBy N U ≃+ TorsionCoords I N)
    (row : ∀ x i, basePt (basis.symm x).val i = (β.symm (x.1 i)).val)
    (Q P : U) (hQ : N • Q = P) (logZ : I → ℂ)
    (hR : ∀ i, complexPointEmbedding W L (φ (basePt P i)) = uni (logZ i)) :
    ∃ Q' : U, N • Q' = P ∧
      ∀ i, complexPointEmbedding W L (φ (basePt Q' i)) = uni (logZ i / N) := by
  let f (i : I) : U →+ H := by
    letI := datum.isMon i
    exact mapFieldPoints (datum.baseMap i)
  let g (i : I) := (complexPointEmbedding W L).comp (φ.comp (f i))
  have doc (i : I) : ∃ v, uni (Λ v / N) = uni (logZ i / N) - g i Q := by
    obtain ⟨x,hx⟩ := surj (uni (logZ i / N) - g i Q)
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hz : uni (N • x) = 0 := by
      rw [map_nsmul,hx,nsmul_sub,← map_nsmul,← map_nsmul,hQ,nsmul_eq_mul,mul_div_cancel₀ _ hn]
      exact sub_eq_zero.mpr (hR i).symm
    obtain ⟨v,hv⟩ := (exactness _).mp hz
    exact ⟨v,by rw [hv,nsmul_eq_mul,mul_div_cancel_left₀ _ hn,hx]⟩
  choose v hv using doc
  let r : TorsionCoords I N := (fun i => (((v i).1 : ZMod N),((v i).2 : ZMod N)),0)
  let y := basis.symm r
  refine ⟨Q+y.val,by rw [smul_add,hQ,show N • y.val = 0 from y.property,add_zero],?_⟩
  intro i
  have he : g i y.val = uni (Λ (v i) / N) :=
    (congrArg (fun a => complexPointEmbedding W L (φ a)) (row r i)).trans (hβ (v i))
  change g i (Q+y.val) = _
  rw [map_add,he,hv,add_sub_cancel]
#print axioms hpRootBaseDatum
end
end Q484.Height.MarkedProjection

