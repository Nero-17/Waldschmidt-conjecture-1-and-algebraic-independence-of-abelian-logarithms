import Q484.CrystalFull.TransportComplement
import Q484.CrystalFull.TransportGraphOrder

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull HahnSeries
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 1800000

theorem transport_atlas_cover {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    [DecidableEq V.FunctionField] (A : TraceAtlas V) (P : V.Point) :
    (0 ≤ (A.F P (traceGenericX V)).order ∧ 0 ≤ (A.F P (traceGenericY V)).order) ∨
    (0 ≤ (A.F P (traceGenericX V / traceGenericY V)).order ∧
      0 ≤ (A.F P (traceGenericY V)⁻¹).order) := by
  cases P with
  | some x y h =>
    obtain ⟨hx,hy⟩ := A.expansion x y h
    exact Or.inl ⟨trace_expansion_regular _ _ hx,trace_expansion_regular _ _ hy⟩
  | zero =>
    right
    have hx : A.F 0 (traceGenericX V) ≠ 0 := by
      intro h
      have e := A.ox
      rw [h,order_zero] at e
      omega
    have hy : A.F 0 (traceGenericY V) ≠ 0 := by
      intro h
      have e := A.oy
      rw [h,order_zero] at e
      omega
    have hi := order_mul hy (inv_ne_zero hy)
    rw [mul_inv_cancel₀ hy,order_one,A.oy] at hi
    change 0 ≤ (A.F 0 (traceGenericX V / traceGenericY V)).order ∧
      0 ≤ (A.F 0 (traceGenericY V)⁻¹).order
    rw [div_eq_mul_inv,map_mul,map_inv₀,order_mul hx (inv_ne_zero hy),A.ox]
    omega

theorem transport_graph_cover (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    ∃ pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField,
      tracePullEval A a pull ∧ ∃ d e : R, d+e = 1 ∧
      (d:E.toAffine.FunctionField)*pull X ∈ R ∧ (d:E.toAffine.FunctionField)*pull Y ∈ R ∧
      (e:E.toAffine.FunctionField)*pull (X/Y) ∈ R ∧ (e:E.toAffine.FunctionField)*pull Y⁻¹ ∈ R := by
  intro X Y R
  obtain ⟨pull,n,he,hn,ho⟩ := transport_graph_order E A a T ga
  refine ⟨pull,he,transport_complement R A.F A.affine _ _ _ _ ?_⟩
  intro p
  simp only [ho]
  rcases transport_atlas_cover A (a p) with h|h
  · exact Or.inl ⟨mul_nonneg hn.le h.1,mul_nonneg hn.le h.2⟩
  · exact Or.inr ⟨mul_nonneg hn.le h.1,mul_nonneg hn.le h.2⟩

end Q484.Crystal
