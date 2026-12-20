import Q484.CrystalFull.LiftArbitrary
import Q484.CrystalFull.LiftRationalDefinition
import Q484.CrystalFull.LiftSpecializes

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

/- The single-pair input below is the pointwise form of Deuring's
lifting theorem (Sutherland, MIT 18.783, 2022, Lecture 21, slide 13).
Only one finite-field curve and one nonzero map occur in this input.
The prime and the embedding on its residue field are outputs. -/
set_option maxHeartbeats 1800000 in
theorem simultaneous_marked_lifts
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)]
    (single : ∀ (k : IntermediateField (ZMod p) (ResidueField B)), Finite k →
      ∀ (V : WeierstrassCurve k), V.IsElliptic →
      ∀ (T : Bool × Bool → MvPolynomial Bool k)
        (Y : WeierstrassCurve (ResidueField B)) [h : Y.IsElliptic]
        (a : AddMonoid.End Y.toAffine.Point),
        V.map (algebraMap k (ResidueField B)) = Y → a ≠ 0 →
        represents Y (MvPolynomial.map (algebraMap k (ResidueField B)) ∘ T) a →
        AtSomePlace (K := K) p V T)
    {I : Type*} [Finite I]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i)) (nz : ∀ i, β i ≠ 0) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, DefinedMarkedGraph B F (Y i) (β i) := by
  haveI := trace_residue_closed B
  haveI := residue_algebraic_over_field B (ZMod p)
  obtain ⟨k,hk,h⟩ := common_finite_field_of_rational_maps (p := p) Y β rat nz
  choose V T good eq graph using h
  exact common_graph_of_arbitrary_places B p L (algebraMap k (ResidueField B))
    V T Y β eq graph (fun i => single k hk (V i) (good i) (T i) (Y i) (β i)
      (eq i) (nz i) (graph i))

end Q484.CrystalFull
