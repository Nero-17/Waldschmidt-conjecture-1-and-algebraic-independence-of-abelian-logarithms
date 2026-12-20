import Q484.CrystalFull.LiftCoefficients
import Q484.CrystalFull.LiftInverse

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

def restrictIntegralInclusion {K : Type*} [Field K] [CharZero K] (R : Subring K)
    {F M : IntermediateField ℚ K} (h : F ≤ M) :
    integralPart R F →+* integralPart R M :=
  (integralPart R F).subtype.codRestrict (integralPart R M)
    (fun x => h (show R.subtype x.val ∈ F from x.property))

theorem linear_marking_over.mono {K : Type*} [Field K] [CharZero K]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)]
    {F M : IntermediateField ℚ K} (inc : F ≤ M)
    {D Y : WeierstrassCurve.Affine (ResidueField B)} [D.IsElliptic] [Y.IsElliptic]
    {e : D.Point ≃+ Y.Point} (h : linear_marking_over B F e) :
    linear_marking_over B M e := by
  obtain ⟨a,b,c,d,t,eq⟩ := h
  let i := restrictIntegralInclusion B.toSubring inc
  exact ⟨i a,i b,i c,i d,i t,eq⟩

theorem descend_both_markings {K I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [IsAlgClosed (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (D Y : I → WeierstrassCurve.Affine (ResidueField B))
    [∀ i, (D i).IsElliptic] [∀ i, (Y i).IsElliptic]
    (e : ∀ i, (D i).Point ≃+ (Y i).Point) (he : ∀ i, traceLinearCoords (e i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, linear_marking_over B F (e i) ∧ linear_marking_over B F (e i).symm := by
  obtain ⟨M,hM,hL,h⟩ := descend_linear_markings B L D Y e he
  obtain ⟨F,hF,inc,k⟩ := descend_linear_markings B M Y D (fun i => (e i).symm)
    (fun i => inverse_linear_marking (e i) (he i))
  exact ⟨F,hF,hL.trans inc,fun i => ⟨(h i).mono inc,k i⟩⟩

end Q484.CrystalFull
