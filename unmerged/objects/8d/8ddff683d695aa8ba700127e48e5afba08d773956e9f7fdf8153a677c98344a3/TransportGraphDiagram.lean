import Q484.CrystalFull.TransportGraphDouble
import Q484.CrystalFull.TransportGraphRestrict
namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 2100000

theorem transport_graph_diagram (E : WeierstrassCurve L) [E.IsElliptic]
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
      let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
      let U := transportOpen R (d:E.toAffine.FunctionField)
      let V := transportOpen S b
      tracePullEval A a pull ∧ (t:E.toAffine.FunctionField) =
        Y - algebraMap L E.toAffine.FunctionField c ∧ d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
        b ∈ S ∧ (A.F 0 b).coeff 0 ≠ 0 ∧
    ∃ (l : R →ₐ[L] U) (r : C →ₐ[L] V)
      (h : ↥(R ⊔ C : Subalgebra L E.toAffine.FunctionField) →ₐ[L] ↥(U ⊔ V : Subalgebra L E.toAffine.FunctionField)),
      (∀ x : R, (l x : E.toAffine.FunctionField) = pull (x : E.toAffine.FunctionField)) ∧ (∀ y : C, (r y : E.toAffine.FunctionField) = pull (y : E.toAffine.FunctionField)) ∧
      (∀ z : ↥(R ⊔ C : Subalgebra L E.toAffine.FunctionField), (h z : E.toAffine.FunctionField) = pull (z : E.toAffine.FunctionField)) ∧
      (∀ x : R, h (Subalgebra.inclusion le_sup_left x) = Subalgebra.inclusion le_sup_left (l x)) ∧
      (∀ y : C, h (Subalgebra.inclusion le_sup_right y) = Subalgebra.inclusion le_sup_right (r y)) := by
  intro X Y R
  obtain ⟨pull,c,d,e,t,n,hp,ht,nd,ne,cp,dx,dy,hb,hn,bx,by'⟩ := transport_graph_double E A a T ga
  refine ⟨pull,c,d,e,t,n,hp,ht,nd,ne,cp,hb,hn,?_⟩
  have nb : (e:E.toAffine.FunctionField)^3/(t:E.toAffine.FunctionField)^n ≠ 0 := by
    intro h
    apply hn
    rw [h,map_zero,HahnSeries.coeff_zero]
  exact transport_restrict_diagram pull
    (transport_restrict_pair pull X Y R d.val (fun h => nd (Subtype.ext h)) dx dy)
    (transport_restrict_pair pull (X/Y) Y⁻¹ _ _ nb bx by')

end Q484.Crystal
