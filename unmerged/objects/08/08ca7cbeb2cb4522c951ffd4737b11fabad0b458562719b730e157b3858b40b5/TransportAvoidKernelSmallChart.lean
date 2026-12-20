import Q484.CrystalFull.TransportAvoidKernelMarkedChart
import Q484.CrystalFull.TransportAvoidKernelChartEnlarge
namespace Q484.Crystal
universe u
open Q484.CrystalFull Filter IsLocalRing
set_option maxHeartbeats 2600000
theorem transport_vertical_small_chart {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (E : WeierstrassCurve F) [E.IsElliptic] (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [Algebra O E.toAffine.FunctionField]
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ x, red ((a^n) x) = (β^n) (red x))
    (n : ℕ) (A : TraceAtlas E.toAffine)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (hp : tracePullEval A (a^n) p)
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O F) = E) (gd : W.map (residue O) = D)
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R O]
    [Algebra R E.toAffine.FunctionField] (tower : ∀ z, algebraMap R E.toAffine.FunctionField z = algebraMap O E.toAffine.FunctionField (algebraMap R O z))
    [FaithfulSMul R E.toAffine.FunctionField]
    (clear : ∀ s : O, ∃ r t : R, r ≠ 0 ∧ algebraMap R O r * s = algebraMap R O t)
    (fc : ∀ i, algebraMap O E.toAffine.FunctionField i = algebraMap F E.toAffine.FunctionField (algebraMap O F i))
    (B : WeierstrassCurve.Affine R) {L : Type u} [CommRing L] [Algebra R L]
    [Algebra B.CoordinateRing L] [IsScalarTower R B.CoordinateRing L]
    (d : B.CoordinateRing) [IsLocalization.Away d L]
    (l : B.CoordinateRing →ₐ[R] L)
    (jU : L →ₐ[R] E.toAffine.FunctionField)
    (inj : Function.Injective (jU.toRingHom.comp (algebraMap B.CoordinateRing L)))
    (c : R)
    (hx : jU (pdLocX B L) = traceGenericX E.toAffine)
    (hy : jU (pdLocY B L) = traceGenericY E.toAffine -
      algebraMap F E.toAffine.FunctionField (algebraMap O F (algebraMap R O c)))
    (hu : jU (l (traceFrobX B)) = p (jU (pdLocX B L)))
    (hv : jU (l (traceFrobY B)) = p (jU (pdLocY B L))) :
    TraceChartAction ((residue O).comp (algebraMap R O))
      (fun b => if b then pdLocY B L + algebraMap R L c else pdLocX B L)
      (fun b => if b then l (traceFrobY B) + algebraMap R L c else l (traceFrobX B))
      D D (β^n : AddMonoid.End D.toAffine.Point) := by
  letI := trace_residue_closed O
  obtain ⟨ar,h⟩ := transport_vertical_marked O E D a β T g rat ne red sur spec comm
  obtain ⟨U,gen,sp⟩ := h n
  letI : IsScalarTower R (↥O) E.toAffine.FunctionField := IsScalarTower.of_algebraMap_eq tower
  obtain ⟨j,I,ii,hj,hi⟩ := transport_vertical_chart_enlarge (S := ↥O) clear B d jU inj
  let X := Localization.Away ((traceCurveExtension B O).affine d)
  have act := transport_vertical_chart_of_embedding (O := ↥O) (algebraMap O F) (residue O) A (a^n)
    p hp U gen (β^n) sp red sur ar (comm n) W ge gd I ii (fun z => (I.commutes z).trans (fc z))
    (algebraMap R O c) (j (pdLocX B L)) (j (pdLocY B L)) (j (l (traceFrobX B))) (j (l (traceFrobY B)))
    ((hi _).trans hx) ((hi _).trans hy) (by rw [hi,hu,hx]) (by rw [hi,hv,hy,map_sub,p.commutes])
  intro P hp' f hf hs
  obtain ⟨q,qc,qj⟩ := transport_vertical_chart_extend (S := ↥O) B d (residue O) f hf j hj
  have v := act P hp' q qc (by
    funext b
    rw [← hs]
    cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
      map_add,qj,qc,hf,RingHom.comp_apply])
  refine ⟨v.1,?_⟩
  rw [← v.2]
  funext b
  cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
    map_add,qj,qc,hf,RingHom.comp_apply]
#print axioms transport_vertical_small_chart
end Q484.Crystal
