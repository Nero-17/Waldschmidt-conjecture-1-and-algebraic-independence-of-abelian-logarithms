import Q484.CrystalFull.TransportAvoidKernelCover
import Q484.CrystalFull.Deuring72VeluPoints

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull HahnSeries
set_option maxHeartbeats 3200000

theorem transport_torsor_velu_den24 {L : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point)
    [Fintype (Multiplicative φ.ker)] [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker)
    (c : L) (avoid : ∀ P, φ P = 0 → (A.F P (traceGenericY V)).coeff 0 ≠ c) :
    let R := Algebra.adjoin L ({traceGenericX V,traceGenericY V} : Set V.FunctionField)
    let p := pull (traceGenericX W)
    let q := pull (traceGenericY W)
    ∃ d e : R, d.val + (traceGenericY V - algebraMap L V.FunctionField c)*e.val = 1 ∧
      d.val*p ∈ R ∧ d.val*q ∈ R ∧ e.val*(p/q) ∈ R ∧ e.val*q⁻¹ ∈ R ∧
      0 ≤ (A.F 0 (p/q)).order ∧ 0 ≤ (A.F 0 q⁻¹).order := by
  intro R p q
  have hom := trace_pull_translate A B φ pull ev
  have pole := trace_origin_pole A B φ pull hom ev
  have index := trace_unramified_degree A B φ pull degree hom pole
  let f := (A.F 0).comp pull
  have tgt := (equation_iff ..).mp (trace_generic_nonsingular W).1
  obtain ⟨ox,oy⟩ := trace_parameter_order W f (traceGenericX W) (traceGenericY W) tgt pole index
  have ord := trace_order_translate A.F B.F A.τ B.τ A.translate B.translate φ pull hom
    (trace_origin_order W f (B.F 0) ox oy B.ox B.oy)
  haveI : IsFractionRing R V.FunctionField := trace_generic_fraction V
  let t : R := ⟨traceGenericY V - algebraMap L V.FunctionField c,
    R.sub_mem (Algebra.subset_adjoin (by simp)) (R.algebraMap_mem c)⟩
  have inf := transport_infinity_regular B
  obtain ⟨d,e,_,_,cp,dx,dy,ex,ey⟩ :=
    transport_shift_complement R A.F A.affine p q (p/q) q⁻¹ t (by
      intro P
      unfold p q
      rw [← map_div₀, ← map_inv₀]
      simp only [ord,Nat.cast_one,one_mul]
      by_cases hp : φ P = 0
      · right
        rw [hp]
        refine ⟨?_,inf⟩
        change (A.F P (traceGenericY V - algebraMap L V.FunctionField c)).coeff 0 ≠ 0
        rw [map_sub,(A.F P).commutes,HahnSeries.coeff_sub,LaurentSeries.algebraMap_apply,
          HahnSeries.C_apply,coeff_single_same]
        exact sub_ne_zero.mpr (avoid P hp)
      · left
        generalize ha : φ P = Q at hp ⊢
        cases Q with
        | zero => exact (hp rfl).elim
        | some x y h =>
          obtain ⟨hx,hy⟩ := B.expansion x y h
          exact ⟨trace_expansion_regular _ _ hx,trace_expansion_regular _ _ hy⟩)
  obtain ⟨a,b,h⟩ := cp
  refine ⟨a*d,b*e,?_,?_,?_,?_,?_,?_⟩
  · rw [← mul_assoc b, mul_comm b t, mul_assoc] at h
    exact congrArg Subtype.val h
  · change a.val*d.val*p ∈ R
    rw [mul_assoc]
    exact R.mul_mem a.property dx
  · change a.val*d.val*q ∈ R
    rw [mul_assoc]
    exact R.mul_mem a.property dy
  · change b.val*e.val*(p/q) ∈ R
    rw [mul_assoc]
    exact R.mul_mem b.property ex
  · change b.val*e.val*q⁻¹ ∈ R
    rw [mul_assoc]
    exact R.mul_mem b.property ey
  · unfold p q
    rw [← map_div₀,← map_inv₀,ord,ord,map_zero]
    simpa only [Nat.cast_one,one_mul] using inf

#print axioms transport_torsor_velu_den24
end Q484.Crystal
