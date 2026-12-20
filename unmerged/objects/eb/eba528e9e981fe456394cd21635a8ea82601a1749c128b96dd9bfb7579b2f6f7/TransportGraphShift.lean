import Q484.CrystalFull.TransportGoodShift

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull HahnSeries
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 1800000

theorem transport_infinity_regular {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    [DecidableEq V.FunctionField] (A : TraceAtlas V) :
    0 ≤ (A.F 0 (traceGenericX V / traceGenericY V)).order ∧
      0 ≤ (A.F 0 (traceGenericY V)⁻¹).order := by
  rcases transport_atlas_cover A 0 with h|h
  · have hx := h.1
    rw [A.ox] at hx
    omega
  · exact h

theorem transport_graph_shift (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField) (c : L) (d e t : R),
      tracePullEval A a pull ∧ (t:E.toAffine.FunctionField) =
        Y - algebraMap L E.toAffine.FunctionField c ∧ d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
      (d:E.toAffine.FunctionField)*pull X ∈ R ∧ (d:E.toAffine.FunctionField)*pull Y ∈ R ∧
      (e:E.toAffine.FunctionField)*pull (X/Y) ∈ R ∧ (e:E.toAffine.FunctionField)*pull Y⁻¹ ∈ R ∧
      0 ≤ (A.F 0 (pull (X/Y))).order ∧ 0 ≤ (A.F 0 (pull Y⁻¹)).order := by
  intro X Y R
  haveI := finite_kernel_of_graph ga
  haveI : IsFractionRing R E.toAffine.FunctionField := trace_generic_fraction E.toAffine
  obtain ⟨pull,n,he,hn,ho⟩ := transport_graph_order E A a T ga
  obtain ⟨c,hc⟩ := (Set.finite_range (fun p : a.ker => (A.F p.val Y).coeff 0)).exists_notMem
  let t : R := ⟨Y - algebraMap L E.toAffine.FunctionField c,
    R.sub_mem (Algebra.subset_adjoin (by simp)) (R.algebraMap_mem c)⟩
  have inf := transport_infinity_regular A
  obtain ⟨d,e,nd,ne,cp,dx,dy,ex,ey⟩ :=
    transport_shift_complement R A.F A.affine (pull X) (pull Y) (pull (X/Y)) (pull Y⁻¹) t (by
      intro p
      simp only [ho]
      by_cases hp : a p = 0
      · right
        rw [hp]
        refine ⟨?_,mul_nonneg hn.le inf.1,mul_nonneg hn.le inf.2⟩
        change (A.F p (Y - algebraMap L E.toAffine.FunctionField c)).coeff 0 ≠ 0
        rw [map_sub,(A.F p).commutes,HahnSeries.coeff_sub,LaurentSeries.algebraMap_apply,
          HahnSeries.C_apply,coeff_single_same]
        exact sub_ne_zero.mpr (fun h => hc ⟨⟨p,hp⟩,h⟩)
      · left
        generalize ha : a p = q at hp ⊢
        cases q with
        | zero => exact (hp rfl).elim
        | some x y h =>
          obtain ⟨hx,hy⟩ := A.expansion x y h
          exact ⟨mul_nonneg hn.le (trace_expansion_regular _ _ hx),
            mul_nonneg hn.le (trace_expansion_regular _ _ hy)⟩)
  refine ⟨pull,c,d,e,t,he,rfl,nd,ne,cp,dx,dy,ex,ey,?_⟩
  rw [ho,ho,map_zero]
  exact ⟨mul_nonneg hn.le inf.1,mul_nonneg hn.le inf.2⟩

end Q484.Crystal

