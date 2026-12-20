import Q484.CrystalFull.TransportAvoidKernelChartEmbedding
namespace Q484.Crystal
open Q484.CrystalFull Filter IsLocalRing
set_option maxHeartbeats 2600000
theorem transport_vertical_marked_chart {F : Type*} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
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
    (B : WeierstrassCurve.Affine O) {L : Type*} [CommRing L] [Algebra O L]
    [Algebra B.CoordinateRing L] [IsScalarTower O B.CoordinateRing L] (jU : L →ₐ[O] E.toAffine.FunctionField)
    (inj : Function.Injective jU)
    (fc : ∀ i, algebraMap O E.toAffine.FunctionField i = algebraMap F E.toAffine.FunctionField ((algebraMap O F) i))
    (c : O) (i : B.CoordinateRing →ₐ[O] E.toAffine.FunctionField)
    (l : B.CoordinateRing →ₐ[O] L)
    (fi : ∀ x, jU (algebraMap B.CoordinateRing L x) = i x)
    (fl : ∀ x, jU (l x) = p (i x))
    (hx : i (traceFrobX B) = traceGenericX E.toAffine)
    (hy : i (traceFrobY B) = traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField ((algebraMap O F) c)) :
    TraceChartAction (residue O)
      (fun b => if b then pdLocY B L + algebraMap O L c else pdLocX B L)
      (fun b => if b then l (traceFrobY B) + algebraMap O L c else l (traceFrobX B))
      D D (β^n : AddMonoid.End D.toAffine.Point) := by
  letI := trace_residue_closed O
  obtain ⟨ar,h⟩ := transport_vertical_marked O E D a β T g rat ne red sur spec comm
  obtain ⟨U,gen,sp⟩ := h n
  have hu := (fl (traceFrobX B)).trans (congrArg p hx)
  have hv := (fl (traceFrobY B)).trans (congrArg p hy)
  rw [map_sub,p.commutes] at hv
  exact transport_vertical_chart_of_embedding (O := ↥O) (algebraMap O F) (residue O) A (a^n)
    p hp U gen (β^n) sp red sur ar (comm n) W ge gd jU inj (fun j => (jU.commutes j).trans (fc j))
    c (pdLocX B L) (pdLocY B L) (l (traceFrobX B)) (l (traceFrobY B))
    ((fi _).trans hx) ((fi _).trans hy) hu hv
#print axioms transport_vertical_marked_chart
end Q484.Crystal
