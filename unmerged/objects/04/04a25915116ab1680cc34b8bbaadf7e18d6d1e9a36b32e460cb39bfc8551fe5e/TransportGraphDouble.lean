import Q484.CrystalFull.TransportGraphShift
import Q484.CrystalFull.TransportShiftInfinity

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 2100000

theorem transport_graph_double (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField) (c : L) (d e t : R) (n : ℕ),
      let S := Algebra.adjoin L ({X/(t:E.toAffine.FunctionField),(t:E.toAffine.FunctionField)⁻¹} :
        Set E.toAffine.FunctionField)
      let b := (e:E.toAffine.FunctionField)^3/(t:E.toAffine.FunctionField)^n
      tracePullEval A a pull ∧ (t:E.toAffine.FunctionField) =
        Y - algebraMap L E.toAffine.FunctionField c ∧ d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
      (d:E.toAffine.FunctionField)*pull X ∈ R ∧ (d:E.toAffine.FunctionField)*pull Y ∈ R ∧
      b ∈ S ∧ (A.F 0 b).coeff 0 ≠ 0 ∧ b*pull (X/Y) ∈ S ∧ b*pull Y⁻¹ ∈ S := by
  intro X Y R
  obtain ⟨pull,c,d,e,t,hp,ht,nd,ne,cp,dx,dy,ex,ey,ox,oy⟩ := transport_graph_shift E A a T ga
  have h := transport_shift_infinity E (A.F 0) X Y A.ox A.oy
    ((equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1)
    e.val e.property (fun h => ne (Subtype.ext h)) c
  change (t:E.toAffine.FunctionField) = Y - algebraMap L E.toAffine.FunctionField c at ht
  rw [← ht] at h
  obtain ⟨n,hb,_,hn,hc⟩ := h
  exact ⟨pull,c,d,e,t,n,hp,ht,nd,ne,cp,dx,dy,hb,hn,hc _ ex ox,hc _ ey oy⟩

end Q484.Crystal
