import Q484.Crystal.TraceResidueSurj
import Q484.Crystal.TraceValuationRoot
import Q484.CrystalFull.Deuring72ChangeIntegral
import Q484.CrystalFull.Deuring72Linear
import Q484.CrystalFull.Deuring72Neron
import Q484.CrystalFull.Deuring72NeronBase
import Q484.CrystalFull.Deuring72Surj

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve

set_option maxHeartbeats 1800000 in
theorem deuring72_at_place_of_generic_change
    {K k : Type*} [Field K] [DecidableEq K] [IsAlgClosed K] [Infinite K] [Field k]
    (p : ℕ) (B : ValuationSubring K) [CharP (ResidueField B) p]
    [DecidableEq (ResidueField B)] [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)]
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* ResidueField B) (Y : WeierstrassCurve (ResidueField B))
    [Y.IsElliptic] (eq : V.map i = Y)
    (α : AddMonoid.End Y.toAffine.Point)
    (graph : represents Y (MvPolynomial.map i ∘ T) α)
    (W U : WeierstrassCurve B) [W.IsElliptic] [U.IsElliptic]
    (E F : WeierstrassCurve K) [E.IsElliptic] [F.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (ge : W.map B.toSubring.subtype = E) (sp : W.map (residue B) = D)
    (gf : U.map B.toSubring.subtype = F) (sy : U.map (residue B) = Y)
    (v : VariableChange K) (gen : v • E = F)
    (r : E.toAffine.Point →+ D.toAffine.Point) (r' : F.toAffine.Point →+ Y.toAffine.Point)
    (res : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r)
    (res' : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) F Y r')

    (β : AddMonoid.End E.toAffine.Point) (m : ℤ)
    (rat : TraceRationalMap (β - (m : AddMonoid.End E.toAffine.Point)))
    (shift : ∀ x, r' (traceChangeTo E v F gen (β x)) =
      α (r' (traceChangeTo E v F gen x)) + m • r' (traceChangeTo E v F gen x)) :
    AtSomePlace (K := K) p V T := by
  have hr : Function.Surjective r := TracePointResidue.surjective (B := ↥B)
    B.toSubring.subtype (residue B) res W ge.symm sp.symm
    (show Function.Surjective (residue B) from residue_surjective) (trace_valuation_root B)
  have hr' : Function.Surjective r' := TracePointResidue.surjective (B := ↥B)
    B.toSubring.subtype (residue B) res' U gf.symm sy.symm
    (show Function.Surjective (residue B) from residue_surjective) (trace_valuation_root B)
  have rel : v • W.map B.toSubring.subtype = U.map B.toSubring.subtype := by
    rw [ge, gf, gen]
  obtain ⟨w,hw⟩ := deuring72_change_integral B W U v rel
  have spec := (deuring72_neron_models B W U v rel w hw).2
  rw [sp,sy] at spec
  subst v
  have comm := deuring72_neron_specialization B.toSubring.subtype (residue B) w
    E F D Y gen spec r r' res res'
  refine deuring72_neron_at_place p B V T i Y eq α graph W inferInstance E D ge sp r res
    (r'.comp (traceChangeTo E _ F gen)) hr (hr'.comp (deuring72_surj E _ F gen))
    (fun x => (comm x).2) ?_ β m rat shift
  intro e he
  exact deuring72_linear_surjective D _ Y spec e r hr (fun x => (he x).trans (comm x).1)

#print axioms deuring72_at_place_of_generic_change
end Q484.CrystalFull
