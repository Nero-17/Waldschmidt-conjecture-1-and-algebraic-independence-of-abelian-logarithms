import Q484.CrystalFull.Deuring72VeluCompare
import Q484.Crystal.TraceFiniteChart
import Q484.Crystal.TraceSepFactor
import Q484.Crystal.TraceSurjective
import Q484.Crystal.TraceRegular

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem deuring72_velu_at {L : Type*} [Field L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point)
    [Fintype (Multiplicative φ.ker)] [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker) :
    ∃ a b c d e : L, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      (∑ i : Multiplicative φ.ker, A.τ (i.toAdd : V.Point) (traceGenericX V)) =
        algebraMap L V.FunctionField a * pull (traceGenericX W) + algebraMap L V.FunctionField b ∧
      (∑ i : Multiplicative φ.ker, A.τ (i.toAdd : V.Point) (traceGenericY V)) =
        algebraMap L V.FunctionField c * pull (traceGenericY W) +
        algebraMap L V.FunctionField d * pull (traceGenericX W) + algebraMap L V.FunctionField e := by
  have hom := trace_pull_translate A B φ pull ev
  have pole := trace_origin_pole A B φ pull hom ev
  have index := trace_unramified_degree A B φ pull degree hom pole
  let f := (A.F 0).comp pull
  have tgt := (equation_iff ..).mp (trace_generic_nonsingular W).1
  obtain ⟨ox,oy⟩ := trace_parameter_order W f (traceGenericX W) (traceGenericY W) tgt pole index
  have ord := trace_order_translate A.F B.F A.τ B.τ A.translate B.translate φ pull hom
    (trace_origin_order W f (B.F 0) ox oy B.ox B.oy)
  let H := Multiplicative φ.ker
  let kernel : H → V.Point := fun a => (a.toAdd : V.Point)
  have hk (a : H) : φ (kernel a) = 0 := a.toAdd.property
  have full (P : V.Point) (h : φ P = 0) : P ∈ Set.range kernel :=
    ⟨Multiplicative.ofAdd (⟨P,h⟩ : φ.ker),rfl⟩
  have hn (a : H) (ha : a ≠ 1) : kernel a ≠ 0 := by
    intro h
    apply ha
    exact congrArg Multiplicative.ofAdd (show a.toAdd = (0 : φ.ker) from Subtype.ext h)
  obtain ⟨act,comm,sm⟩ := trace_kernel_action A.τ A.zero A.add kernel rfl (fun _ _ => rfl)
  have tr (P : V.Point) (a : H) (z : V.FunctionField) :
      A.F P (a • z) = A.F (P + kernel a) z := by rw [sm,A.translate]
  have ht (a : H) (z : V.FunctionField) : A.F (kernel a) z = A.F 0 (a • z) := by
    rw [tr,zero_add]
  have inv (a : H) (z : W.FunctionField) : a • pull z = pull z := by
    rw [sm,hom,hk,B.zero]
    rfl
  have src := trace_expansion_away V A.F _ _ A.expansion
  have away := trace_expansion_away W B.F _ _ B.expansion
  have hs := trace_source_pole_of_kernel A.F φ kernel hk full (traceGenericX V) (traceGenericY V)
    src (fun q a z => by rw [tr])
  have hx (q : V.Point) (hq : q ∉ Set.range kernel) :
      0 ≤ (A.F q (pull (traceGenericX W))).order ∧
      0 ≤ (A.F q (pull (traceGenericY W))).order := by
    rw [ord,ord]
    exact away _ (fun h => hq (full q h))
  have h := deuring72_velu_compare (H := H) W (A.F 0) (traceRegular A.F (Set.range kernel))
    (trace_regular A.F 0 kernel ht (trace_global_constant A)) V
    (pull (traceGenericX W)) (pull (traceGenericY W)) (traceGenericX V) (traceGenericY V)
    ⟨fun q hq => (hx q hq).1,fun a => inv a _⟩ ⟨fun q hq => (hx q hq).2,fun a => inv a _⟩
    (fun a q hq => (hs q hq a).1) (fun a q hq => (hs q hq a).2)
    ox oy A.ox A.oy (by
      simpa only [WeierstrassCurve.toAffine,WeierstrassCurve.map,map_add,map_mul,map_pow,pull.commutes] using congrArg pull tgt)
    ((equation_iff ..).mp (trace_generic_nonsingular V).1) (fun a ha => by
      rw [← ht,← ht]
      exact src _ (hn a ha))
  simpa only [sm,kernel] using h

#print axioms deuring72_velu_at
end Q484.CrystalFull
