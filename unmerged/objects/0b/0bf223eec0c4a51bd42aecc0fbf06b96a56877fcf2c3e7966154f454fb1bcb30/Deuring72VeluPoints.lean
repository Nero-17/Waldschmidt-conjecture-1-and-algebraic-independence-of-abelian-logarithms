import Q484.CrystalFull.Deuring72VeluAt

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

private theorem velu_coeff {L : Type*} [Field L] {s : LaurentSeries L} {x : L}
    (h : traceExpansion s x) : s.coeff 0 = x := by
  obtain ⟨a,rfl,ha⟩ := h
  change (a : LaurentSeries L).coeff 0 = x
  simpa [PowerSeries.coeff_coe] using ha

theorem deuring72_velu_points {L : Type*} [Field L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point)
    [Fintype (Multiplicative φ.ker)] [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker) :
    ∃ a b c d e : L, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : V.Point, φ P ≠ 0 →
      (∑ i : Multiplicative φ.ker, affineCoords V (P + (i.toAdd : V.Point)) false) =
        a * affineCoords W (φ P) false + b ∧
      (∑ i : Multiplicative φ.ker, affineCoords V (P + (i.toAdd : V.Point)) true) =
        c * affineCoords W (φ P) true + d * affineCoords W (φ P) false + e := by
  obtain ⟨a,b,c,d,e,ha,hc,he,hx,hy⟩ := deuring72_velu_at A B φ pull ev degree
  refine ⟨a,b,c,d,e,ha,hc,he,?_⟩
  intro P hp
  have hom := trace_pull_translate A B φ pull ev
  have pole := trace_origin_pole A B φ pull hom ev
  have index := trace_unramified_degree A B φ pull degree hom pole
  let f := (A.F 0).comp pull
  have tgt := (equation_iff ..).mp (trace_generic_nonsingular W).1
  obtain ⟨ox,oy⟩ := trace_parameter_order W f (traceGenericX W) (traceGenericY W) tgt pole index
  have ord := trace_order_translate A.F B.F A.τ B.τ A.translate B.translate φ pull hom
    (trace_origin_order W f (B.F 0) ox oy B.ox B.oy)
  have val : (A.F P (pull (traceGenericX W))).coeff 0 = affineCoords W (φ P) false ∧
      (A.F P (pull (traceGenericY W))).coeff 0 = affineCoords W (φ P) true := by
    have h : ∀ z, (A.F P (pull z)).order = ((1 : ℕ) : ℤ) * (B.F (φ P) z).order :=
      fun z => by rw [ord,Nat.cast_one,one_mul]
    cases hφ : φ P with
    | zero => exact (hp hφ).elim
    | some x y hxy =>
      rw [hφ] at h
      exact ⟨trace_function_pull_coeff _ _ (B.F 0) pull _ h _ (by rw [B.ox]; decide) x
        (B.expansion x y hxy).1, trace_function_pull_coeff _ _ (B.F 0) pull _ h _
        (by rw [B.oy]; decide) y (B.expansion x y hxy).2⟩
  have trans (i : Multiplicative φ.ker) :
      (A.F P (A.τ (i.toAdd : V.Point) (traceGenericX V))).coeff 0 =
        affineCoords V (P + (i.toAdd : V.Point)) false ∧
      (A.F P (A.τ (i.toAdd : V.Point) (traceGenericY V))).coeff 0 =
        affineCoords V (P + (i.toAdd : V.Point)) true := by
    rw [A.translate,A.translate]
    have nz : P + (i.toAdd : V.Point) ≠ 0 := by
      intro h
      apply hp
      simpa only [map_add,show φ (i.toAdd : V.Point) = 0 from i.toAdd.property,add_zero,
        map_zero] using congrArg φ h
    generalize P + (i.toAdd : V.Point) = Q at *
    cases Q with
    | zero => exact (nz rfl).elim
    | some x y hxy => exact ⟨velu_coeff (A.expansion x y hxy).1,velu_coeff (A.expansion x y hxy).2⟩
  have ex := congrArg (localCoeff (A.F P) 0) hx
  have ey := congrArg (localCoeff (A.F P) 0) hy
  rw [← Algebra.smul_def,map_add,map_sum,map_smul] at ex
  rw [← Algebra.smul_def,← Algebra.smul_def,map_add,map_add,map_sum,map_smul,map_smul] at ey
  have con (t : L) : localCoeff (A.F P) 0 (algebraMap L V.FunctionField t) = t := by
    change (A.F P _).coeff 0 = _
    rw [(A.F P).commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same]
  rw [con] at ex
  rw [con] at ey
  constructor
  · simpa only [localCoeff,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,
      fun i => (trans i).1,val.1] using ex
  · simpa only [localCoeff,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,
      fun i => (trans i).2,val.1,val.2] using ey

#print axioms deuring72_velu_points
end Q484.CrystalFull
