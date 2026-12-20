import Q484.CrystalFull.Deuring72CoordDescent
import Q484.CrystalFull.Deuring72TorsionValues
import Q484.CrystalFull.Deuring72TraceOne
import Q484.CrystalFull.Deuring72Pull
import Q484.CrystalFull.Deuring72EvalFraction

namespace Q484.CrystalFull
open Q484.Crystal Filter MvPolynomial WeierstrassCurve.Affine
universe u

set_option maxHeartbeats 3000000 in
theorem deuring72_end_descent {K L : Type u}
    [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    [IsAlgClosed K] [IsAlgClosed L] [CharZero K] [CharZero L]
    (count : TraceTorsionCount.{u} 0) (E : WeierstrassCurve K) [E.IsElliptic]
    (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point)
    (rb : TraceRationalMap b) :
    ∃ β : AddMonoid.End E.toAffine.Point, TraceRationalMap β ∧
      ∀ x, traceKernelPointHom E L (β x) = b (traceKernelPointHom E L x) := by
  classical
  obtain ⟨P,Q,h⟩ := rb
  obtain ⟨A⟩ := trace_atlas (E.map (algebraMap K L)).toAffine
  apply deuring72_coord_descent E L b
  intro i
  have hi := h.mono (fun _ hz => hz i)
  have hg := deuring72_pull E L b i (P i) (Q i) hi
  let good := fun x : E.toAffine.Point =>
    eval (algebraMap K L ∘ affineCoords E.toAffine x) (Q i) ≠ 0 ∧
    eval (algebraMap K L ∘ affineCoords E.toAffine x) (P i) /
      eval (algebraMap K L ∘ affineCoords E.toAffine x) (Q i) =
        affineCoords _ (b (traceKernelPointHom E L x)) i
  obtain ⟨p,q,hQ,hq,he⟩ := deuring72_trace_one count E A good hg (P i) (Q i)
    (fun t => t.property.2.2.1) (by
      intro t
      obtain ⟨n,hn,hx⟩ := t.property.1
      exact deuring72_torsion_values count E b (P i) (Q i) i t.val n hn hx
        t.property.2.2.1 t.property.2.2.2)
  have ev := deuring72_eval_fraction A (P i) (Q i) (MvPolynomial.map (algebraMap K L) p)
    (MvPolynomial.map (algebraMap K L) q) hQ hq he
  refine ⟨p,q,?_⟩
  apply deuring72_pull_map E L b i p q
  filter_upwards [hi,ev] with z hz ez
  exact ⟨ez.1,ez.2.symm.trans hz.2⟩

#print axioms deuring72_end_descent
end Q484.CrystalFull
